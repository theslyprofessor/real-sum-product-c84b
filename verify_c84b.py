#!/usr/bin/env python3
"""
Standalone zero-float pure-stdlib verifier for C_84b <= 1898963/1000000 = 1.898963.

Certifies a new strict upper bound on the real sum-product exponent C_84b,
beating both the live record 1.898969* ([SDP2026c]) and PR #1060 (1.89896792*),
by combining the Lean-verified field tower and prime-valuation code of [SDP2026c]
with an improved 7-atom Gaussian mixture majorant and 16-term Chebyshev radial charge
at s = 26/23, a = 3/10.

Zero floating-point arithmetic is used anywhere in this file (enforced by AST audit).
"""

import ast
import json
import math
import pathlib
import sys
import time
from fractions import Fraction

# Fixed-point scale: 2^96 (~28.9 decimal digits)
BITS = 96
SCALE = 1 << BITS


# =============================================================================
# 1. Outward-Rounded Integer Interval Arithmetic (Zero-Float)
# =============================================================================

def iv_from_int(n):
    v = n << BITS
    return (v, v)


def iv_from_frac(num, den):
    if den < 0:
        num, den = -num, -den
    s = num << BITS
    lo = s // den
    hi = -((-s) // den)
    return (lo, hi)


def iv_from_Fraction(f):
    return iv_from_frac(f.numerator, f.denominator)


def iv_add(a, b):
    return (a[0] + b[0], a[1] + b[1])


def iv_sub(a, b):
    return (a[0] - b[1], a[1] - b[0])


def iv_neg(a):
    return (-a[1], -a[0])


def iv_scale_int(a, k):
    if k >= 0:
        return (a[0] * k, a[1] * k)
    return (a[1] * k, a[0] * k)


def iv_mul(a, b):
    a0, a1 = a
    b0, b1 = b
    p00 = a0 * b0
    p01 = a0 * b1
    p10 = a1 * b0
    p11 = a1 * b1
    lo_raw = min(p00, p01, p10, p11)
    hi_raw = max(p00, p01, p10, p11)
    lo = lo_raw >> BITS
    hi = -((-hi_raw) >> BITS)
    return (lo, hi)


def iv_sqr(a):
    a0, a1 = a
    if a0 >= 0:
        lo_raw = a0 * a0
        hi_raw = a1 * a1
    elif a1 <= 0:
        lo_raw = a1 * a1
        hi_raw = a0 * a0
    else:
        lo_raw = 0
        m = max(-a0, a1)
        hi_raw = m * m
    return (lo_raw >> BITS, -((-hi_raw) >> BITS))


def iv_div(a, b):
    b0, b1 = b
    if b0 <= 0 <= b1:
        raise ZeroDivisionError("Interval division across zero")
    # Compute 1/b first or direct
    a0, a1 = a
    # Candidates for a / b
    q_lo = []
    q_hi = []
    for av in (a0, a1):
        for bv in (b0, b1):
            num = av << BITS
            if bv > 0:
                q_lo.append(num // bv)
                q_hi.append(-((-num) // bv))
            else:
                q_lo.append((-num) // (-bv))
                q_hi.append(-((num) // (-bv)))
    return (min(q_lo), max(q_hi))


def iv_sqrt(a):
    a0, a1 = a
    if a1 < 0:
        raise ValueError("sqrt of negative interval")
    lo_in = max(0, a0) << BITS
    hi_in = a1 << BITS
    lo = math.isqrt(lo_in)
    hi = math.isqrt(hi_in)
    if hi * hi < hi_in:
        hi += 1
    return (lo, hi)


def iv_abs_max(a):
    return max(abs(a[0]), abs(a[1]))


def iv_str(a, digits=12):
    ten_p = 10 ** digits
    lo_d = (a[0] * ten_p) // SCALE
    hi_d = -(((-a[1]) * ten_p) // SCALE)

    def fmt(v):
        sign = "-" if v < 0 else ""
        av = abs(v)
        whole = av // ten_p
        frac = av % ten_p
        return f"{sign}{whole}.{frac:0{digits}d}"

    return f"[{fmt(lo_d)}, {fmt(hi_d)}]"


# =============================================================================
# 2. Certified Transcendental Constants & Functions (Zero-Float)
# =============================================================================

def _compute_atan_inv(m, terms=35):
    """Certified interval for arctan(1/m) for integer m >= 5."""
    # Alternating series: sum_{k=0}^{2*terms-1} (-1)^k / ((2k+1) * m^(2k+1))
    # Even partial sum (ending at +) is upper bound; odd partial sum (ending at -) is lower bound.
    lo_num = 0
    hi_num = 0
    m2 = m * m
    pow_m = m
    for k in range(2 * terms):
        denom = (2 * k + 1) * pow_m
        term_lo = SCALE // denom
        term_hi = -((-SCALE) // denom)
        if k % 2 == 0:
            lo_num += term_lo
            hi_num += term_hi
        else:
            lo_num -= term_hi
            hi_num -= term_lo
        pow_m *= m2
    # After 2*terms (even count), last term was negative (k = 2*terms-1),
    # so true value is >= sum_lo and <= sum_hi + next positive term
    next_denom = (4 * terms + 1) * pow_m
    rem_hi = -((-SCALE) // next_denom)
    return (lo_num, hi_num + rem_hi)


# pi = 16*atan(1/5) - 4*atan(1/239)
IV_PI = iv_sub(iv_scale_int(_compute_atan_inv(5, 32), 16),
               iv_scale_int(_compute_atan_inv(239, 12), 4))
IV_TWO_PI = iv_scale_int(IV_PI, 2)


def _compute_log_1_plus_w_over_1_minus_w(w_iv, terms=26):
    """Certified interval for log((1+w)/(1-w)) = 2 * sum_{k=0}^inf w^{2k+1}/(2k+1) for |w| <= 1/3."""
    # Valid for |w| <= 1/3; remainder <= 2 * |w|^{2*terms+1} / ((2*terms+1) * (1 - w^2))
    w2 = iv_sqr(w_iv)
    acc = (0, 0)
    wp = w_iv
    for k in range(terms):
        d = 2 * k + 1
        term = iv_div(wp, iv_from_int(d))
        acc = iv_add(acc, term)
        wp = iv_mul(wp, w2)
    # Bound remainder: |wp| / ((2*terms+1) * (1 - w2_hi))
    w_abs = iv_abs_max(wp)
    one_minus_w2_lo = SCALE - w2[1]
    if one_minus_w2_lo <= 0:
        raise ValueError("log argument out of range")
    rem_raw = (w_abs << BITS)
    denom = (2 * terms + 1) * one_minus_w2_lo
    rem = -((-rem_raw) // denom)
    acc = (acc[0] - rem, acc[1] + rem)
    return iv_scale_int(acc, 2)


# ln(2) = log((1 + 1/3) / (1 - 1/3))
IV_LN2 = _compute_log_1_plus_w_over_1_minus_w(iv_from_frac(1, 3), terms=36)


def iv_log_point(x_int):
    """Certified interval for log(x_int / SCALE) for positive integer x_int."""
    if x_int <= 0:
        raise ValueError("log of non-positive value")
    # Shift x_int so y = x / 2^m lies in [3/4, 3/2)
    bl = x_int.bit_length()
    m = bl - 1 - BITS
    # Now x_int / 2^(BITS + m) is in [1, 2).
    # If >= 4/3, shift m up by 1 so y is in [2/3, 4/3) => |w| = |(y-1)/(y+1)| <= 1/5!
    if m >= 0:
        y_lo = x_int >> m
        y_hi = -((-x_int) >> m)
    else:
        y_lo = x_int << (-m)
        y_hi = y_lo
    if 3 * y_lo >= 4 * SCALE:
        m += 1
        if m >= 0:
            y_lo = x_int >> m
            y_hi = -((-x_int) >> m)
        else:
            y_lo = x_int << (-m)
            y_hi = y_lo
    y_iv = (y_lo, y_hi)
    one = iv_from_int(1)
    w_iv = iv_div(iv_sub(y_iv, one), iv_add(y_iv, one))
    # |w| <= 1/5 => (1/5)^45 < 2^{-104}
    ln_y = _compute_log_1_plus_w_over_1_minus_w(w_iv, terms=24)
    return iv_add(ln_y, iv_scale_int(IV_LN2, m))


def iv_log(a):
    """Certified interval for log(a) using monotonicity."""
    if a[0] <= 0:
        raise ValueError("log of non-positive interval")
    lo = iv_log_point(a[0])[0]
    hi = iv_log_point(a[1])[1]
    return (lo, hi)


def iv_exp_point(x_int):
    """Certified interval for exp(x_int / SCALE)."""
    # Range reduce: x = m * ln2 + r with |r| <= ln2 / 2
    ln2_mid = (IV_LN2[0] + IV_LN2[1]) >> 1
    if x_int >= 0:
        m = (x_int + (ln2_mid >> 1)) // ln2_mid
    else:
        m = -(((-x_int) + (ln2_mid >> 1)) // ln2_mid)
    r_iv = iv_sub((x_int, x_int), iv_scale_int(IV_LN2, m))
    # Taylor series up to N = 26: |r| <= 0.35 => 0.35^27 / 27! * 1.5 < 2^{-125}
    N = 26
    acc = iv_from_int(1)
    term = iv_from_int(1)
    fact = 1
    for k in range(1, N + 1):
        fact *= k
        term = iv_div(iv_mul(term, r_iv), iv_from_int(k))
        acc = iv_add(acc, term)
    # Remainder bound: 2 * |r|^{N+1} / (N+1)!
    r_max = iv_abs_max(r_iv)
    # Compute r_max^{N+1} / SCALE^N / (N+1)!
    p = SCALE
    for _ in range(N + 1):
        p = -((-(p * r_max)) >> BITS)
    rem = -((-2 * p) // (fact * (N + 1)))
    res = (max(0, acc[0] - rem), acc[1] + rem)
    if m >= 0:
        return (res[0] << m, res[1] << m)
    shift = -m
    return (res[0] >> shift, -((-res[1]) >> shift))


def iv_exp(a):
    """Certified interval for exp(a) using monotonicity."""
    lo = iv_exp_point(a[0])[0]
    hi = iv_exp_point(a[1])[1]
    return (lo, hi)


def iv_pow_frac(a, p_num, p_den):
    return iv_exp(iv_mul(iv_from_frac(p_num, p_den), iv_log(a)))


# Bernoulli numbers B_{2k} for k = 1..7 (exact Fractions)
_BERNOULLI_2K = [
    Fraction(1, 6),       # B_2
    Fraction(-1, 30),     # B_4
    Fraction(1, 42),      # B_6
    Fraction(-1, 30),     # B_8
    Fraction(5, 66),      # B_10
    Fraction(-691, 2730), # B_12
    Fraction(7, 6),       # B_14 (positive! Stieltjes remainder is in (0, B_14/(14*13*z^13)))
]


def iv_lgamma_frac(x_frac):
    """
    Certified interval for log(Gamma(x)) for positive rational x via shift to z = x + 12
    and Stirling's asymptotic series with Stieltjes' rigorous remainder theorem.
    """
    N_shift = 12
    z_frac = x_frac + N_shift
    z_iv = iv_from_Fraction(z_frac)
    # (z - 1/2) * log(z) - z + (1/2) * log(2*pi)
    half = iv_from_frac(1, 2)
    res = iv_sub(iv_mul(iv_sub(z_iv, half), iv_log(z_iv)), z_iv)
    res = iv_add(res, iv_mul(half, iv_log(IV_TWO_PI)))
    # Sum k = 1..6: B_{2k} / (2k*(2k-1)*z^{2k-1})
    inv_z = iv_div(iv_from_int(1), z_iv)
    inv_z2 = iv_sqr(inv_z)
    p = inv_z
    for idx in range(6):
        k = idx + 1
        coeff = _BERNOULLI_2K[idx] / (2 * k * (2 * k - 1))
        res = iv_add(res, iv_mul(iv_from_Fraction(coeff), p))
        p = iv_mul(p, inv_z2)
    # Stieltjes remainder for k=6: first omitted term is B_14 / (14*13*z^13) > 0,
    # so exact remainder R_6(z) satisfies 0 < R_6(z) < B_14 / (182 * z^13).
    rem_coeff = _BERNOULLI_2K[6] / (14 * 13)
    rem_hi = iv_mul(iv_from_Fraction(rem_coeff), p)[1]
    res = (res[0], res[1] + rem_hi)
    # Subtract log(prod_{j=0}^{N_shift-1} (x + j))
    prod_frac = Fraction(1, 1)
    for j in range(N_shift):
        prod_frac *= (x_frac + j)
    res = iv_sub(res, iv_log(iv_from_Fraction(prod_frac)))
    return res


def iv_log_beta_frac(a_frac, b_frac):
    """Certified interval for log(Beta(a, b)) = lgamma(a) + lgamma(b) - lgamma(a + b)."""
    return iv_sub(iv_add(iv_lgamma_frac(a_frac), iv_lgamma_frac(b_frac)),
                  iv_lgamma_frac(a_frac + b_frac))


# =============================================================================
# 3. Chebyshev Polynomials & Exact Rational Moments
# =============================================================================

def cheb_basis_in_L(deg):
    """
    Returns list of polynomials P_j(L) = T_j(2L - 1) - (1 if j even else 0)
    for j = 1..deg, each as a list of exact integer coefficients in powers of L.
    """
    # T_0(2L-1) = [1], T_1(2L-1) = [-1, 2]
    T = [[1], [-1, 2]]
    for j in range(2, deg + 1):
        prev1 = T[j - 1]
        prev2 = T[j - 2]
        # T_j = 2*(2L - 1)*T_{j-1} - T_{j-2} = (4L - 2)*T_{j-1} - T_{j-2}
        cur = [0] * (len(prev1) + 1)
        for i, c in enumerate(prev1):
            cur[i] -= 2 * c
            cur[i + 1] += 4 * c
        for i, c in enumerate(prev2):
            cur[i] -= c
        T.append(cur)
    basis = []
    for j in range(1, deg + 1):
        poly = list(T[j])
        if j % 2 == 0:
            poly[0] -= 1
        basis.append(poly)
    return basis


def build_phi_poly_L(phi_cheb_fracs):
    """Combine Chebyshev coefficients into a single exact Fraction polynomial in L."""
    deg = len(phi_cheb_fracs)
    basis = cheb_basis_in_L(deg)
    poly = [Fraction(0)] * (deg + 1)
    for coeff, bpoly in zip(phi_cheb_fracs, basis):
        for i, bc in enumerate(bpoly):
            poly[i] += coeff * bc
    return poly


def poly_deriv(poly):
    return [poly[i] * i for i in range(1, len(poly))]


def iv_eval_cheb_phi(x_iv, phi_cheb_iv):
    """Evaluate phi(x) = sum_{j=1}^deg c_j * (T_j(x) - (1 if j even else 0)) via Clenshaw/direct."""
    # Direct Chebyshev recurrence in interval arithmetic (well-conditioned on [-1, 1])
    t_prev2 = iv_from_int(1)
    t_prev1 = x_iv
    two_x = iv_scale_int(x_iv, 2)
    one = iv_from_int(1)
    acc = iv_mul(phi_cheb_iv[0], t_prev1)
    for idx in range(1, len(phi_cheb_iv)):
        j = idx + 1
        t_cur = iv_sub(iv_mul(two_x, t_prev1), t_prev2)
        if j % 2 == 0:
            term = iv_mul(phi_cheb_iv[idx], iv_sub(t_cur, one))
        else:
            term = iv_mul(phi_cheb_iv[idx], t_cur)
        acc = iv_add(acc, term)
        t_prev2, t_prev1 = t_prev1, t_cur
    return acc


def iv_eval_cheb_dphi_dx(x_iv, phi_cheb_iv):
    """Evaluate d(phi)/dx = sum_{j=1}^deg c_j * j * U_{j-1}(x) using Chebyshev U_k."""
    u_prev2 = iv_from_int(1)  # U_0
    u_prev1 = iv_scale_int(x_iv, 2)  # U_1
    two_x = u_prev1
    acc = phi_cheb_iv[0]  # j=1: c_1 * 1 * U_0
    if len(phi_cheb_iv) >= 2:
        acc = iv_add(acc, iv_mul(iv_scale_int(phi_cheb_iv[1], 2), u_prev1))
    for idx in range(2, len(phi_cheb_iv)):
        j = idx + 1
        u_cur = iv_sub(iv_mul(two_x, u_prev1), u_prev2)
        acc = iv_add(acc, iv_mul(iv_scale_int(phi_cheb_iv[idx], j), u_cur))
        u_prev2, u_prev1 = u_prev1, u_cur
    return acc


def compute_cheb_M2(phi_cheb_frac):
    """Exact universal upper bound on |phi''(x)| for x in [-1, 1]: sum |c_j| * j^2*(j^2-1)/3."""
    tot = Fraction(0)
    for idx, c in enumerate(phi_cheb_frac):
        j = idx + 1
        tot += abs(c) * Fraction(j * j * (j * j - 1), 3)
    return tot


def iv_phi_mean_value(x_iv, phi_cheb_iv, M2_hi):
    """Tight mean-value enclosure of phi on x_iv subset [-1, 1] using point derivative + M2 bound."""
    xm = (x_iv[0] + x_iv[1]) >> 1
    dx = (x_iv[1] - x_iv[0] + 1) >> 1
    val_m = iv_eval_cheb_phi((xm, xm), phi_cheb_iv)
    if dx == 0:
        return val_m
    deriv_m = iv_eval_cheb_dphi_dx((xm, xm), phi_cheb_iv)
    dmax = iv_abs_max(deriv_m) + (-((-(M2_hi * dx)) >> BITS))
    rad = -((-(dmax * dx)) >> BITS)
    return (val_m[0] - rad, val_m[1] + rad)


def iv_h_linear_on_u(u0, u1, phi_cheb_iv, M2_hi):
    """
    Certified 1st-order lower bound on h(u) = log(1 + u^2) + phi(u^2) for u in [u0, u1]:
      h(u) >= h_mid_lo + beta_u * (u - u_m) - eps_u * du
    where beta_u = (g_lo + g_hi)/2, eps_u = (g_hi - g_lo)/2, and h'(u) in [g_lo, g_hi].
    Uses point evaluation of dphi/dx at xm + exact Markov bound M2*dx (zero interval blowup!).
    """
    one = iv_from_int(1)
    um = (u0 + u1) >> 1
    du = (u1 - u0 + 1) >> 1
    Lm_iv = iv_div(one, iv_add(one, iv_sqr((um, um))))
    xm_iv = iv_sub(iv_scale_int(Lm_iv, 2), one)
    h_mid_lo = iv_sub(iv_eval_cheb_phi(xm_iv, phi_cheb_iv), iv_log(Lm_iv))[0]
    if du == 0:
        return (h_mid_lo, (0, 0), 0, 0)
    u_iv = (u0, u1)
    L_lo = iv_div(one, iv_add(one, iv_sqr((u1, u1))))[0]
    L_hi = iv_div(one, iv_add(one, iv_sqr((u0, u0))))[1]
    L_iv = (L_lo, L_hi)
    x_lo = 2 * L_lo - SCALE
    x_hi = 2 * L_hi - SCALE
    xm = (x_lo + x_hi) >> 1
    dx = (x_hi - x_lo + 1) >> 1
    # dphi/dx on [x_lo, x_hi] enclosed via point eval at xm +/- M2_hi * dx
    dp_m = iv_eval_cheb_dphi_dx((xm, xm), phi_cheb_iv)
    dp_rad = -((-(M2_hi * dx)) >> BITS)
    dphi_dx = (dp_m[0] - dp_rad, dp_m[1] + dp_rad)
    factor = iv_sub(one, iv_mul(iv_scale_int(L_iv, 2), dphi_dx))
    g_iv = iv_mul(iv_mul(iv_scale_int(u_iv, 2), L_iv), factor)
    beta = (g_iv[0] + g_iv[1]) >> 1
    eps = (g_iv[1] - g_iv[0] + 1) >> 1
    return (h_mid_lo, (beta, beta), eps, du)


# =============================================================================
# 4. Certified Enclosure of Majorant M(z) and Derivative -M'(z)
# =============================================================================

def iv_smooth_point(z_int, a_iv, B_iv, s_frac, gamma_s_iv):
    """
    Certified interval enclosure [lo, hi] for S(z) = B * int_0^1 tau^{s-1} exp(-a*z*tau) dtau
    at z = z_int / SCALE >= 0.
    """
    if z_int == 0:
        return iv_div(B_iv, iv_from_Fraction(s_frac))
    x_iv = iv_mul(a_iv, (z_int, z_int))
    if x_iv[1] <= (22 << BITS):
        s_num, s_den = s_frac.numerator, s_frac.denominator
        # Lower bound from x_lo, upper bound from x_hi + geometric tail
        term_lo = iv_from_frac(s_den, s_num)[0]
        term_hi = iv_from_frac(s_den, s_num)[1]
        acc_lo = term_lo
        acc_hi = term_hi
        x_lo, x_hi = x_iv[0], x_iv[1]
        N_terms = 85
        for n in range(1, N_terms + 1):
            denom = s_num + n * s_den
            term_lo = ((term_lo * x_lo) >> BITS) * s_den // denom
            term_hi = -(((-(((-((-(term_hi * x_hi)) >> BITS)) * s_den))) // denom))
            acc_lo += term_lo
            acc_hi += term_hi
            if term_hi == 0:
                break
        # Geometric tail upper bound for n > N_terms: ratio <= x_hi / (s + N_terms + 1) < 22/86 < 1/3
        if term_hi > 0:
            acc_hi += term_hi  # since ratio < 1/3, sum_{k>=1} r^k < 1/2 < 1
        exp_neg_x = iv_exp(iv_neg(x_iv))
        lo = (((B_iv[0] * exp_neg_x[0]) >> BITS) * acc_lo) >> BITS
        hi = -(((-(((-((-(B_iv[1] * exp_neg_x[1])) >> BITS)) * acc_hi))) >> BITS))
        return (lo, hi)
    else:
        xs = iv_pow_frac(x_iv, s_frac.numerator, s_frac.denominator)
        main_iv = iv_div(iv_mul(B_iv, gamma_s_iv), xs)
        s_minus_1 = iv_from_Fraction(s_frac - 1)
        denom = iv_sub(x_iv, s_minus_1)
        err_hi = iv_mul(iv_div(B_iv, denom), iv_exp(iv_neg(x_iv)))[1]
        return (max(0, main_iv[0] - err_hi), main_iv[1])


def iv_major_and_lambda_point(z_int, a_iv, B_iv, s_frac, gamma_s_iv, rates_iv, fees_iv):
    """
    Certified (log_M_lo, lam_iv) at z = z_int / SCALE >= 0,
    where lam = -M'(z)/M(z) > 0.
    """
    M_iv = iv_smooth_point(z_int, a_iv, B_iv, s_frac, gamma_s_iv)
    # -S'(z) = a*B * int_0^1 tau^s exp(-a*z*tau) dtau (same integral with s+1, a*B, Gamma(s+1)=s*Gamma(s))
    aB_iv = iv_mul(a_iv, B_iv)
    gamma_s1_iv = iv_mul(iv_from_Fraction(s_frac), gamma_s_iv)
    neg_Mp_iv = iv_smooth_point(z_int, a_iv, aB_iv, s_frac + 1, gamma_s1_iv)
    for r_iv, f_iv in zip(rates_iv, fees_iv):
        rz_iv = iv_mul(r_iv, (z_int, z_int))
        e_iv = iv_exp(iv_neg(rz_iv))
        fe_iv = iv_mul(f_iv, e_iv)
        M_iv = iv_add(M_iv, fe_iv)
        neg_Mp_iv = iv_add(neg_Mp_iv, iv_mul(r_iv, fe_iv))
    assert M_iv[0] > 0, "M_lo <= 0"
    log_M_lo = iv_log_point(M_iv[0])[0]
    lam_iv = iv_div(neg_Mp_iv, M_iv)
    return (log_M_lo, lam_iv)


# =============================================================================
# 5. Full Verification Pipeline (Stages 1-4)
# =============================================================================

def verify_witness(w, verbose=True):
    """
    Runs full zero-float verification of witness dict w.
    Raises AssertionError if any condition fails.
    Returns summary dict of certified quantities.
    """
    c_frac = Fraction(w["c_num"], w["c_den"])
    s_frac = Fraction(w["s_num"], w["s_den"])
    a_frac = Fraction(w["a_num"], w["a_den"])
    B_frac = Fraction(w["B_num"], w["B_den"])
    R_cut = int(w["R_cut"])
    rates_frac = [Fraction(rn, w["rates_den"]) for rn in w["rates_num"]]
    fees_frac = [Fraction(fn, w["fees_den"]) for fn in w["fees_num"]]
    phi_cheb_frac = [Fraction(pn, w["phi_cheb_den"]) for pn in w["phi_cheb_num"]]
    ext = w["external_sdp2026c"]
    log_rd_frac = Fraction(ext["log_rd_num"], ext["log_rd_den"])
    mark_in_frac = Fraction(ext["mark_in_num"], ext["mark_in_den"])
    mark_out_frac = Fraction(ext["mark_out_num"], ext["mark_out_den"])
    real_loss_frac = Fraction(ext["real_places_loss_num"], ext["real_places_loss_den"])
    reserve_frac = Fraction(ext["reserve_margin_num"], ext["reserve_margin_den"])

    # Basic sanity
    assert Fraction(0) < c_frac < Fraction(1), "c must be in (0, 1)"
    assert s_frac > Fraction(1), "s must be > 1"
    assert a_frac > Fraction(0) and B_frac > Fraction(0), "a, B must be > 0"
    assert len(rates_frac) == len(fees_frac) > 0, "atoms mismatch"
    for r, f in zip(rates_frac, fees_frac):
        assert r > 0 and f >= 0, "invalid atom"

    # Intervals for parameters
    a_iv = iv_from_Fraction(a_frac)
    B_iv = iv_from_Fraction(B_frac)
    s_iv = iv_from_Fraction(s_frac)
    rates_iv = [iv_from_Fraction(r) for r in rates_frac]
    fees_iv = [iv_from_Fraction(f) for f in fees_frac]
    phi_cheb_iv = [iv_from_Fraction(p) for p in phi_cheb_frac]
    M2_hi = iv_from_Fraction(compute_cheb_M2(phi_cheb_frac))[1]
    gamma_s_iv = iv_exp(iv_lgamma_frac(s_frac))

    # -------------------------------------------------------------------------
    # STAGE 1: Exact rational moments, toll, C_tot, and J_eff
    # -------------------------------------------------------------------------
    k_frac = 2 * c_frac * s_frac
    deg = len(phi_cheb_frac)
    # Exact Beta(k-c, c) moments: E[L^m] = prod_{i=0}^{m-1} (k - c + i) / (k + i)
    moments = [Fraction(1, 1)]
    for m in range(1, deg + 1):
        moments.append(moments[-1] * (k_frac - c_frac + m - 1) / (k_frac + m - 1))

    phi_poly_L = build_phi_poly_L(phi_cheb_frac)
    E_phi_exact = sum(coeff * moments[i] for i, coeff in enumerate(phi_poly_L))
    toll_exact = 2 * s_frac * E_phi_exact

    # Exact total cost C_tot = B / (a*(s-1)) + sum(f_j / r_j)
    C_tot_exact = B_frac / (a_frac * (s_frac - 1)) + sum(
        f / r for f, r in zip(fees_frac, rates_frac)
    )
    J_eff_iv = iv_mul(iv_from_Fraction(C_tot_exact), iv_exp(iv_from_Fraction(toll_exact)))

    if verbose:
        print(f"[Stage 1] C_tot = {iv_str(iv_from_Fraction(C_tot_exact), 8)}, "
              f"toll = {iv_str(iv_from_Fraction(toll_exact), 8)}, "
              f"J_eff = {iv_str(J_eff_iv, 8)}")

    # -------------------------------------------------------------------------
    # STAGE 2: Final Margin Certification (ReserveGap + [SDP2026c])
    # -------------------------------------------------------------------------
    log_Z_iv = iv_log_beta_frac(c_frac, k_frac - c_frac)
    one_minus_c_iv = iv_from_Fraction(1 - c_frac)
    two_minus_c_iv = iv_from_Fraction(2 - c_frac)
    c_iv = iv_from_Fraction(c_frac)

    # margin = log_Z - (1-c)*(log_rd - log(pi)) - c*log(J_eff)
    #          + (2-c)*mark_in - mark_out - real_loss
    term_rd = iv_mul(one_minus_c_iv, iv_sub(iv_from_Fraction(log_rd_frac), iv_log(IV_PI)))
    term_J = iv_mul(c_iv, iv_log(J_eff_iv))
    term_mark = iv_sub(iv_mul(two_minus_c_iv, iv_from_Fraction(mark_in_frac)),
                       iv_from_Fraction(mark_out_frac))
    margin_iv = iv_sub(
        iv_add(iv_sub(iv_sub(log_Z_iv, term_rd), term_J), term_mark),
        iv_from_Fraction(real_loss_frac),
    )
    reserve_iv = iv_from_Fraction(reserve_frac)
    assert margin_iv[0] > reserve_iv[1], (
        f"Margin check failed: margin = {iv_str(margin_iv, 10)} <= reserve {iv_str(reserve_iv, 10)}"
    )

    if verbose:
        print(f"[Stage 2] log(Beta) = {iv_str(log_Z_iv, 10)}, "
              f"margin = {iv_str(margin_iv, 10)} > {iv_str(reserve_iv, 10)}")

    # -------------------------------------------------------------------------
    # STAGE 3: Certified Tail Proof for ALL u, v >= 0 with u + v >= R_cut
    # -------------------------------------------------------------------------
    # 3a. Check tail domination: sum_{r_j <= a} f_j >= B / (a * R_cut^2 - (s - 1))
    denom_tail = a_frac * (R_cut * R_cut) - (s_frac - 1)
    assert denom_tail > 0, "a * R_cut^2 must exceed s - 1"
    f_sub_a = sum(f for r, f in zip(rates_frac, fees_frac) if r <= a_frac)
    f0_req = B_frac / denom_tail
    assert f_sub_a >= f0_req, (
        f"Tail domination failed: sum_{{r<=a}} f_j = {f_sub_a} < {f0_req}"
    )

    # 3b. Tail cushion gamma_tail = (1/s) * log(B * Gamma(s) / a^s) > 0
    a_pow_s_iv = iv_pow_frac(a_iv, s_frac.numerator, s_frac.denominator)
    tail_ratio_iv = iv_div(iv_mul(B_iv, gamma_s_iv), a_pow_s_iv)
    assert tail_ratio_iv[0] > SCALE, f"B*Gamma(s)/a^s <= 1: {iv_str(tail_ratio_iv, 8)}"
    gamma_tail_iv = iv_div(iv_log(tail_ratio_iv), s_iv)
    gamma_tail_lo = gamma_tail_iv[0]

    # 3c. Certify log((1+u^2)(1+v^2)/(u+v)^2) + phi(u^2) + phi(v^2) + gamma_tail >= 0
    #     for all 0 <= u <= v with u + v >= R_cut.
    Lv_max_frac = Fraction(4, 4 + R_cut * R_cut)
    Lv_max_hi = iv_from_Fraction(Lv_max_frac)[1]
    R_cut_iv = iv_from_int(R_cut)

    stack = [(0, SCALE, 0, Lv_max_hi)]
    tail_boxes = 0
    max_tail_boxes = 20000
    while stack:
        lu0, lu1, lv0, lv1 = stack.pop()
        tail_boxes += 1
        assert tail_boxes <= max_tail_boxes, "Tail proof exceeded box limit (likely false!)"
        if lu0 > 0 and lv0 > 0:
            u_max_hi = iv_sqrt(iv_div((SCALE - lu0, SCALE - lu0), (lu0, lu0)))[1]
            v_max_hi = iv_sqrt(iv_div((SCALE - lv0, SCALE - lv0), (lv0, lv0)))[1]
            if u_max_hi + v_max_hi < R_cut_iv[0]:
                continue
        if lu1 < lv0:
            continue

        t1_hi = iv_sqrt(iv_mul((lv1, lv1), (SCALE - lu0, SCALE - lu0)))[1]
        t2_hi = iv_sqrt(iv_mul((lu1, lu1), (SCALE - lv0, SCALE - lv0)))[1]
        g_hi = min(SCALE, t1_hi + t2_hi)
        if g_hi < SCALE:
            geom_lo = -2 * iv_log_point(g_hi)[1]
        else:
            geom_lo = 0

        xu_iv = (2 * lu0 - SCALE, 2 * lu1 - SCALE)
        xv_iv = (2 * lv0 - SCALE, 2 * lv1 - SCALE)
        phi_u_lo = iv_phi_mean_value(xu_iv, phi_cheb_iv, M2_hi)[0]
        phi_v_lo = iv_phi_mean_value(xv_iv, phi_cheb_iv, M2_hi)[0]

        if geom_lo + phi_u_lo + phi_v_lo + gamma_tail_lo >= 0:
            continue

        du = lu1 - lu0
        dv = lv1 - lv0
        assert du > 1 or dv > 1, (
            f"Tail inequality failed near L_u in [{lu0},{lu1}], L_v in [{lv0},{lv1}]"
        )
        if du >= dv * 4:
            lm = (lu0 + lu1) >> 1
            stack.append((lu0, lm, lv0, lv1))
            stack.append((lm, lu1, lv0, lv1))
        else:
            lm = (lv0 + lv1) >> 1
            stack.append((lu0, lu1, lv0, lm))
            stack.append((lu0, lu1, lm, lv1))

    if verbose:
        print(f"[Stage 3] Tail certified for all u+v >= {R_cut} in {tail_boxes} boxes "
              f"(gamma_tail = {iv_str(gamma_tail_iv, 8)})")

    # -------------------------------------------------------------------------
    # STAGE 4: Certified Compact Proof for ALL 0 <= u <= v with u + v <= R_cut
    # -------------------------------------------------------------------------
    # Adaptive 2D bisection on (u, v) in [0, R_cut]^2 with O(delta^2) convex tangent bound
    R_int = R_cut << BITS
    compact_stack = [(0, R_int, 0, R_int)]
    compact_boxes = 0
    max_compact_boxes = 250000
    M_cache = {}
    h_cache = {}
    s_lo, s_hi = s_iv
    neg_tol = -(SCALE >> 20)
    min_d = SCALE >> 18

    while compact_stack:
        u0, u1, v0, v1 = compact_stack.pop()
        if u0 > v1 or u0 + v0 > R_int:
            continue
        compact_boxes += 1
        assert compact_boxes <= max_compact_boxes, (
            "Compact proof exceeded box limit (inequality likely violated!)"
        )
        um = (u0 + u1) >> 1
        vm = (v0 + v1) >> 1
        rm = um + vm
        zm = (rm * rm) >> BITS

        m_entry = M_cache.get(zm)
        if m_entry is None:
            m_entry = iv_major_and_lambda_point(
                zm, a_iv, B_iv, s_frac, gamma_s_iv, rates_iv, fees_iv
            )
            M_cache[zm] = m_entry
        log_M_lo, (lam_lo, lam_hi) = m_entry

        hu_entry = h_cache.get((u0, u1))
        if hu_entry is None:
            hu_entry = iv_h_linear_on_u(u0, u1, phi_cheb_iv, M2_hi)
            h_cache[(u0, u1)] = hu_entry
        hu_mid_lo, (bu, _), eps_u, du = hu_entry

        hv_entry = h_cache.get((v0, v1))
        if hv_entry is None:
            hv_entry = iv_h_linear_on_u(v0, v1, phi_cheb_iv, M2_hi)
            h_cache[(v0, v1)] = hv_entry
        hv_mid_lo, (bv, _), eps_v, dv = hv_entry

        # Midpoint value F_m_lo = log_M_lo + s*(hu_mid_lo + hv_mid_lo)
        h_mid_sum = hu_mid_lo + hv_mid_lo
        s_h_lo = (s_lo * h_mid_sum) >> BITS if h_mid_sum >= 0 else (s_hi * h_mid_sum) >> BITS
        F_m_lo = log_M_lo + s_h_lo

        if F_m_lo < neg_tol:
            raise AssertionError(
                f"Compact inequality violated at midpoint u={iv_str((um, um), 6)}, "
                f"v={iv_str((vm, vm), 6)}: F_m_lo={iv_str((F_m_lo, F_m_lo), 8)}"
            )

        # Inlined outward bounds for |s*beta - 2*lam*rm|
        tlr_lo = (2 * lam_lo * rm) >> BITS
        tlr_hi = -((-(2 * lam_hi * rm)) >> BITS)

        if bu >= 0:
            sbu_lo = (s_lo * bu) >> BITS
            sbu_hi = -((-(s_hi * bu)) >> BITS)
        else:
            sbu_lo = (s_hi * bu) >> BITS
            sbu_hi = -((-(s_lo * bu)) >> BITS)
        gu_max = max(abs(sbu_lo - tlr_hi), abs(sbu_hi - tlr_lo))

        if bv >= 0:
            sbv_lo = (s_lo * bv) >> BITS
            sbv_hi = -((-(s_hi * bv)) >> BITS)
        else:
            sbv_lo = (s_hi * bv) >> BITS
            sbv_hi = -((-(s_lo * bv)) >> BITS)
        gv_max = max(abs(sbv_lo - tlr_hi), abs(sbv_hi - tlr_lo))

        err_u = -((-(gu_max * du)) >> BITS) + -((-(s_hi * (-((-(eps_u * du)) >> BITS)))) >> BITS)
        err_v = -((-(gv_max * dv)) >> BITS) + -((-(s_hi * (-((-(eps_v * dv)) >> BITS)))) >> BITS)
        dr = du + dv
        z_quad_err = -((-(lam_hi * (-((-(dr * dr)) >> BITS) + 2))) >> BITS)

        if F_m_lo - err_u - err_v - z_quad_err >= 0:
            continue

        if du < min_d and dv < min_d:
            raise AssertionError(
                f"Compact inequality failed at u={iv_str((u0, u1), 6)}, v={iv_str((v0, v1), 6)}"
            )
        if err_u >= err_v:
            compact_stack.append((u0, um, v0, v1))
            compact_stack.append((um, u1, v0, v1))
        else:
            compact_stack.append((u0, u1, v0, vm))
            compact_stack.append((u0, u1, vm, v1))

    exp_bound = 2 - c_frac
    if verbose:
        print(f"[Stage 4] Compact region 0 <= u <= v, u+v <= {R_cut} certified in "
              f"{compact_boxes} boxes ({len(M_cache)} unique z evals)")
        print(f"[PASS] Certified C_84b <= {exp_bound.numerator}/{exp_bound.denominator} "
              f"= {iv_str(iv_from_Fraction(exp_bound), 8)}")

    return {
        "bound_frac": exp_bound,
        "C_tot": C_tot_exact,
        "toll": toll_exact,
        "J_eff_iv": J_eff_iv,
        "margin_iv": margin_iv,
        "tail_boxes": tail_boxes,
        "compact_boxes": compact_boxes,
    }


# =============================================================================
# 6. AST Zero-Float Audit & 6/6 Negative Controls
# =============================================================================

def audit_zero_float(filepath):
    """AST-level check ensuring zero float literals, zero float() calls, zero float-math imports."""
    src = pathlib.Path(filepath).read_text(encoding="utf-8")
    tree = ast.parse(src, filename=str(filepath))
    banned_imports = {"numpy", "scipy", "decimal", "mpmath", "sympy"}
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            raise AssertionError(f"Float literal found at line {node.lineno}: {node.value}")
        if isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id == "float":
                raise AssertionError(f"float() call found at line {node.lineno}")
            if isinstance(node.func, ast.Attribute) and node.func.attr in {
                "exp", "log", "log10", "log2", "sqrt", "pow", "gamma", "lgamma", "sin", "cos"
            }:
                if isinstance(node.func.value, ast.Name) and node.func.value.id == "math":
                    raise AssertionError(f"Float math.{node.func.attr} found at line {node.lineno}")
        if isinstance(node, (ast.Import, ast.ImportFrom)):
            mods = [a.name for a in node.names] if isinstance(node, ast.Import) else [node.module or ""]
            for m in mods:
                if m.split(".")[0] in banned_imports:
                    raise AssertionError(f"Banned import found at line {node.lineno}: {m}")
    return True


def run_negative_controls(base_w):
    """Run 6 planted-error negative controls; every one MUST be rejected."""
    import copy

    controls = []

    # NC1: Claimed exponent too aggressive (c = 0.101039 -> 2-c = 1.898961)
    w1 = copy.deepcopy(base_w)
    w1["c_num"] = 101039
    controls.append(("NC1_exponent_too_low", w1))

    # NC2: Deflate atom fees by 0.2% (breaks compact majorant)
    w2 = copy.deepcopy(base_w)
    w2["fees_num"] = [(f * 998) // 1000 for f in w2["fees_num"]]
    controls.append(("NC2_deflated_atoms", w2))

    # NC3: Remove tail cushion (B*Gamma(s)/a^s < 1)
    w3 = copy.deepcopy(base_w)
    w3["B_num"] = (w3["B_num"] * 999) // 1000
    controls.append(("NC3_tail_cushion_broken", w3))

    # NC4: Zero out all sub-a atoms (rates <= 0.30, indices 0..3 -> breaks tail domination)
    w4 = copy.deepcopy(base_w)
    w4["fees_num"][0] = 0
    w4["fees_num"][1] = 0
    w4["fees_num"][2] = 0
    w4["fees_num"][3] = 0
    controls.append(("NC4_tail_domination_broken", w4))

    # NC5: Perturb radial charge (breaks compact/tail comparison)
    w5 = copy.deepcopy(base_w)
    w5["phi_cheb_num"][1] += 20000
    controls.append(("NC5_corrupted_phi", w5))

    # NC6: Worse root discriminant (4.13870 instead of 4.13867079 -> breaks margin)
    w6 = copy.deepcopy(base_w)
    w6["external_sdp2026c"]["log_rd_num"] = 413870000
    controls.append(("NC6_worse_root_disc", w6))

    passed = 0
    for name, wc in controls:
        try:
            verify_witness(wc, verbose=False)
        except AssertionError as exc:
            passed += 1
            print(f"  [NC PASS] {name}: rejected ({exc})")
        else:
            raise AssertionError(f"NEGATIVE CONTROL FAILED: {name} was accepted!")
    return passed, len(controls)


def main():
    t0 = time.monotonic_ns()
    here = pathlib.Path(__file__).resolve().parent
    witness_path = here / "witness_c84b.json"

    print("=== C_84b Zero-Float Standalone Verifier ===")
    audit_zero_float(__file__)
    print("[AST Audit] PASS: 0 float literals, 0 float() calls, 0 float-math imports")

    w = json.loads(witness_path.read_text(encoding="utf-8"))
    res = verify_witness(w, verbose=True)

    print("\n=== Negative Controls (6/6 must be rejected) ===")
    nc_ok, nc_tot = run_negative_controls(w)
    assert nc_ok == nc_tot == 6

    elapsed_ms = (time.monotonic_ns() - t0) // 1000000
    print(f"\nALL CHECKS PASSED: C_84b <= {res['bound_frac'].numerator}/{res['bound_frac'].denominator} "
          f"(NC {nc_ok}/{nc_tot}, runtime {elapsed_ms} ms)")


if __name__ == "__main__":
    main()
