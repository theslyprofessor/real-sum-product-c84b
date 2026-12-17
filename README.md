# C_84b: Real Sum-Product Upper Bound <= 1898963/1000000 = 1.898963

## Record Summary

- **Constant**: `C_84b` (real sum-product exponent)
- **Certified upper bound**: `1898963 / 1000000 = 1.898963` (`c = 101037 / 1000000 = 0.101037`)
- **Live record on main**: `1.898969*` ([SDP2026c])
- **Open PR #1060**: `1.89896792*`
- **Strict gain**:
  - Over live record (`1.898969`): `-0.000006`
  - Over PR #1060 (`1.89896792`): `-0.00000492` (4.56x larger than PR #1060's gain over live)

## Method

We retain the Lean 4 + Palomar-verified arithmetic supply (`SumSupply.fields`: unbounded-degree number fields with a real embedding, `nrRealPlaces <= d / 10^8`, `log(rootDiscriminant) <= 4.13867079`, and `d / 18` distinct prime ideals of norm `729`), the signed prime-valuation code (`MarkGain`: log contributions `>= 0.9268169` for inputs and `<= 1.716404` for outputs), and the selection/mixture framework of [SDP2026c] at the exact same exponent parameter `s = 26/23`.

We strictly improve the archimedean sum-majorant and radial charge statistic:

1. **Lowered Gamma-tail cutoff**: reducing `a` from `0.50415` to `a = 3/10 = 0.30` with `B = 273050 / 1000000` (`B * Gamma(s) / a^s > 1.000798`, tail cushion `gamma_tail > 0.00070617`).
2. **8-atom Gaussian mixture extending to high rate `23.7137`**: replacing the 4-atom mixture (capped at rate `6.0`) with 8 exact rational Gaussian atoms at rates `r in {0.0317, 0.0688, 0.1387, 0.2934, 0.9174, 2.7095, 7.5292, 23.7137}`. The four sub-cutoff atoms (`r <= 0.30`) easily dominate the omitted Gamma tail for all `z >= 14^2 = 196`.
3. **16-term Chebyshev radial charge**: `phi(t) = sum_{j=1}^{16} c_j * (T_j(2L - 1) - 1_{j even})` where `L = 1/(1+t)`. Every odd term is automatically antisymmetric under `t -> 1/t` and every even term vanishes at both `t = 0` and `t = inf`, so `phi(0) + phi(inf) = 0` identically. Exact rational `Beta(k-c, c)` moments yield `C_tot = 8.48637962...`, `toll = 2*s*E[phi] = -0.05822106...`, and effective cost `J_eff in [8.00640157, 8.00640158]` (down from `8.01140` in [SDP2026c]).

## Verification

Run the standalone zero-float pure-stdlib Python 3 verifier:

```bash
python3 -W error verify_c84b.py
```

The verifier performs:
- **AST Zero-Float Audit**: confirms 0 float literals, 0 `float()` calls, and 0 float-math imports.
- **Stage 1**: Exact `Fraction` evaluation of `Beta(k-c, c)` moments, `C_tot`, `toll`, and 96-bit outward-rounded integer interval enclosure of `J_eff`.
- **Stage 2**: Certified `log Beta(c, c(2s-1))` via Stirling's series with Stieltjes' rigorous remainder theorem, confirming total margin `[0.0000041368, 0.0000041369] > 10^{-6}` after subtracting the `5e-7` real-places loss.
- **Stage 3**: Analytic tail domination for all `z >= 14^2` plus 2D interval bisection in compact `(L_u, L_v)` coordinates certifying the majorant for all `u + v >= 14`.
- **Stage 4**: Adaptive 2D branch-and-bound on `0 <= u <= v`, `u + v <= 14` using the convexity of `log M(z)` (exact supporting tangent bound) and Markov's second-derivative bound for Chebyshev polynomials.
- **Negative Controls (6/6)**: rejects inflated `c`, deflated atom fees, broken tail cushion, removed sub-cutoff atoms, corrupted radial charge, and worse root discriminant.

## Files

- `verify_c84b.py`: Standalone zero-float pure-stdlib Python 3 verifier.
- `witness_c84b.json`: Exact rational parameters (`c`, `s`, `a`, `B`, `R_cut`, 8 atoms, 16 Chebyshev coefficients, and cited [SDP2026c] constants).
- `README.md`: Method summary and verification instructions.
