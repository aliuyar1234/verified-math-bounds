"""Append the complete set of Round 4 incidence and product consistency rows."""

from r4_exchange import add as add_exchange
from r4_overlap import add as add_overlap
from r4_excess import add as add_frequency_groups
from r4_excess_global import add as add_global_groups
from r4_identities import add as add_product_identities


def add(model, target, bins):
    add_exchange(model, target)
    add_overlap(model, bins)
    add_frequency_groups(model, bins, partitions=True)
    add_global_groups(model, target)
    return add_product_identities(model, target, bins)
