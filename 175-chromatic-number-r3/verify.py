#!/usr/bin/env python3
"""Replay every finite certificate from both stages. Python standard library only."""
import sys
from pathlib import Path
from fractions import Fraction as Q

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

from harmonic_check import verify_harmonic
from graph_check import check_graph, check_gold
from layers import check_layers
from boolean_check import verify_density, check_pi, PI, Q as PI_SCALE
from tiling_check import verify as check_tilings
from transport_check import verify as check_transport
from eight_check import verify as check_eight
from five_check import verify as check_five
from link_replay import verify as second_links
from link_check import verify as check_links
from polygon_check import verify as check_polygon
from face_check import verify as check_face
from pyramid_check import verify as check_pyramids
from octa_check import verify as check_octa
from sphere_check import area, coupled
from sphere_bound import verify_sphere_bound
from bispectrum_check import verify as check_triples
from bispectrum_replay import run as check_sphere_independently
from map_check import verify as check_interval
from weighted_check import check_bounds, graphs
from weight8_check import verify as check_weight8


def fcc():
    check_pi()
    a=Q(183,200)
    root=Q(14142135,10**7)
    lower=Q(PI,PI_SCALE)*root*(1-3*(1-a)**2*(2+a))/(6*(1+a)**3)
    if not (root**2<2 and (1+a)*root>2 and a*a>Q(3,4) and lower>Q(98778,10**6)):
        raise ArithmeticError('FCC construction')
    print('Clipped FCC construction above 0.098778.',flush=True)


def verify():
    fcc()
    check_layers()
    check_graph()
    check_gold()
    area()
    check_transport()
    check_tilings()
    check_eight()
    check_five()
    check_links()
    second_links()
    check_octa()
    check_pyramids()
    check_face()
    check_polygon()
    check_interval()
    check_weight8()
    print('Weighted drawing obstruction through 14 vertices:',check_bounds(),
          'polynomial intervals,',graphs(),'long-edge graphs.',flush=True)
    verify_sphere_bound()
    check_triples()
    check_sphere_independently()
    coupled(HERE / 'sphere_five.json')
    coupled(HERE / 'sphere_six.json')
    verify_density()
    for name,bound in (('harmonics.json',Q(7,50)),
                       ('strong.json',Q(279,2000)),
                       ('record.json',Q(1241,10000))):
        print('Checking',name,flush=True)
        verify_harmonic(HERE / name,bound)
        if name == "record.json":
            if 8*bound >= 1:
                raise ArithmeticError("density threshold for eight classes")
            print("Eight-class density sum at most",8*bound,"< 1. At least nine measurable colors.",flush=True)
    print("All finite checks passed.",flush=True)


if __name__ == "__main__":
    verify()

