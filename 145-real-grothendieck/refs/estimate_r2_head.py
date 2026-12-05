#!/usr/bin/env python3
"""Estimate a finite Taylor head of the exploratory mixture. No certified bound.

Requires NumPy and SciPy. Usage: python estimate_r2_head.py --degree 95
"""
import argparse
import base64
import gzip
import json
import zlib
from fractions import Fraction
from pathlib import Path

import numpy as np
from scipy.special import erf, ndtr


def hermites(x, n):
    values = [np.ones_like(x), x]
    for k in range(1,n):
        values.append((x*values[-1]-np.sqrt(k)*values[-2])/np.sqrt(k+1))
    return np.array(values[:n+1])


def graph_energy(n, cutoff, d, linear, b, outer):
    # Period-32 Fourier quadrature in the sum of d independent auxiliary inputs.
    s = np.arange(-2048,2048)/128
    shift = s+np.asarray(outer)@np.sin(2*np.arange(1,5)[:,None]*s)
    taper = np.clip((16-abs(s))/4,0,1)
    taper = taper**4*(35-84*taper+70*taper**2-20*taper**3)
    profile = np.vstack([erf(shift/np.sqrt(2))*taper,
                         hermites(-shift,n-1)*np.exp(-shift**2/2)*np.sqrt(2/np.pi)
                         /np.sqrt(np.arange(1,n+1))[:,None]])
    frequencies = np.arange(-cutoff,cutoff+1)
    profile = np.fft.fft(np.fft.ifftshift(profile,axes=1),axis=1)[:,frequencies]/len(s)
    profile = np.where(np.arange(n+1)[:,None]%2==0,profile.imag,profile.real)
    x = np.linspace(-15,15,3001)
    signal = linear*x+np.asarray(b)@np.sin(.75*np.arange(1,7)[:,None]*x)
    features = (hermites(x,n)*np.exp(-x*x/2)*(x[1]-x[0])/np.sqrt(2*np.pi))@np.exp(
        1j*signal[:,None]*(np.pi/16*frequencies))
    features = np.where(np.arange(n+1)[:,None]%2==0,features.real,features.imag)
    left,right = np.triu_indices(len(frequencies))
    weights = np.where(left==right,1,2)
    size = 1 << (d*n).bit_length()
    result = np.zeros((n+1,n+1))
    for k in range(0,len(left),128):
        indices = slice(k,k+128)
        i,j = left[indices],right[indices]
        factors = (features[:,i]*features[:,j]).T
        spectrum = np.fft.rfft(factors,n=size,axis=1)**d
        power = np.fft.irfft(spectrum,n=size,axis=1)[:,:n+1]
        result += ((profile[:,i]*profile[:,j])*weights[indices])@power
    result[(np.arange(n+1)[:,None]+np.arange(n+1))%2==0] = 0
    return np.maximum(result,0)*np.pi/2*(-1.)**np.arange(n+1)


def table_energy(n, item, integrals):
    mats = []
    for blob in item['tables']:
        k = item['grid_size']
        values = np.frombuffer(zlib.decompress(base64.b64decode(blob)),dtype=np.int8).reshape(k,k)
        odd = (values-values[::-1,::-1])/2
        mats.append(integrals@odd@integrals.T)
    b = item['y_grade']
    result = np.zeros((n+1,n+1))
    result[:,::b] = (mats[0]*mats[1])[:,:n//b+1]*np.pi/2
    return result


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--degree',type=int,default=95)
    ap.add_argument('--frequencies',type=int,default=240)
    args=ap.parse_args()
    n = args.degree
    if n < 37 or n%2==0 or not 1<=args.frequencies<=2047:
        ap.error('choose an odd degree of at least 37 and 1 to 2047 frequencies')
    path=Path(__file__).with_name('R2_head_candidate.json.gz')
    with gzip.open(path,'rt') as stream:
        records=json.load(stream)['records']
    edges=np.r_[-np.inf,np.linspace(-6,6,181),np.inf]
    boundary=np.zeros((n+1,len(edges)))
    boundary[0]=ndtr(edges)
    x=edges[1:-1]
    boundary[1:,1:-1]=-hermites(x,n-1)*np.exp(-x*x/2)/np.sqrt(2*np.pi*np.arange(1,n+1))[:,None]
    integrals=np.diff(boundary,axis=1)
    total_weight=sum(Fraction(r['weight']) for r in records)
    result=np.zeros(n+1)
    cache={}
    for record in records:
        poly=list(map(Fraction,record['poly']))
        norm=max(1,sum(map(abs,poly)))
        p=np.zeros(n+1)
        p[1:2*len(poly):2]=[float(v/norm) for v in poly]
        if record['kind']=='table':
            energy=table_energy(n,record,integrals)
        elif record['kind']=='plane':
            energy=np.zeros((n+1,n+1))
            energy[1,0]=1
            for j in range(3,n+1,2):
                energy[j,0]=energy[j-2,0]*(j-2)**2/(j*(j-1))
        else:
            key=record['d'],record['linear'],tuple(record['B']),tuple(record['U'])
            if key not in cache:
                cache[key]=graph_energy(n,args.frequencies,*key)
            energy=cache[key]
        power=np.zeros(n+1)
        power[0]=1
        weight=float(Fraction(record['weight'])/total_weight)
        for j in range(n+1):
            result[j:]+=weight*np.convolve(power[j:],energy[j,:n+1-j])[:n+1-j]
            power=np.convolve(p,power)[:n+1]
    for k in sorted(set([37,n])|{d for d in (51,65,81,101,125) if d<=n}):
        score=result[1]-sum(abs(result[3:k+1:2]))
        print(f'degree {k}, estimated head {score:.12f}, head-only ratio {np.pi/(2*score):.12f}')


if __name__=='__main__':
    main()
