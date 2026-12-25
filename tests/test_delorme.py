"""Cross-check Delorme's angle conventions against independent complex matrices.

These finite checks supplement the parametric Agda proof. They do not
establish soundness of the Euler function over the reals.
"""
import cmath
from itertools import product
from math import atan, cos, sin, pi, sqrt, tau
import random
import unittest


def euler(a, b, c):
    """Definition 3.6. Compute the scalar before reducing any angles."""
    u = cos(b/2)*cos((a+c)/2) + 1j*sin(b/2)*cos((a-c)/2)
    v = cos(b/2)*sin((a+c)/2) - 1j*sin(b/2)*sin((a-c)/2)
    if abs(v) < 1e-14:
        i, j, k = 2*cmath.phase(u), 0, 0
    elif abs(u) < 1e-14:
        i, j, k = 2*cmath.phase(v), pi, 0
    else:
        i = cmath.phase(u) + cmath.phase(v)
        j = 2*cmath.phase(1j + abs(u/v))
        k = cmath.phase(u) - cmath.phase(v)
    s = (a + b + c - i - j - k)/2
    return tuple(t % tau for t in (s, i, j, k))


def z(t, vec):
    x, y = vec
    return x, cmath.exp(1j*t)*y


def x(t, vec):
    a, b = vec
    diff = cmath.exp(1j*t)*(a - b)
    return (a + b + diff)/2, (a + b - diff)/2


class EulerConventions(unittest.TestCase):
    def test_exact_scalar_and_target(self):
        # Both Euler poles, all quarter-turn triples, and generic angles.
        rng = random.Random(333)
        triples = list(product((0, pi/2, pi, 3*pi/2), repeat=3))
        triples += [(rng.uniform(-20, 20), rng.uniform(-20, 20),
                     rng.uniform(-20, 20)) for _ in range(100)]
        for a, b, c in triples:
            with self.subTest(angles=(a, b, c)):
                s, i, j, k = euler(a, b, c)
                for vec in [(1, 0), (0, 1)]:
                    lhs = x(c, z(b, x(a, vec)))
                    rhs = z(k, x(j, z(i, vec)))
                    for l, r in zip(lhs, rhs):
                        self.assertLess(abs(l - cmath.exp(1j*s)*r), 1e-12)

    def test_phase_is_observable(self):
        s, i, j, k = euler(pi/4, pi/2, pi/4)
        self.assertAlmostEqual(s, pi/3 - atan(sqrt(2)))
        self.assertAlmostEqual(i, atan(sqrt(2)))
        self.assertAlmostEqual(k, i)
        self.assertAlmostEqual(j, pi/3)
