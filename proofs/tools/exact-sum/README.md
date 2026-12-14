# ExactSum64 superaccumulator lab (`hce/src/exact_sum.rs`)

Proves arithmetic models of selected operations from the 4,352-bit Kulisch
exact IEEE-754 binary64 sum and dot-product superaccumulator in
`hce/src/exact_sum.rs` (68 little-endian `u64` limbs, `EXPONENT_BIAS = 2148`,
`SUBNORMAL_LSB = 1074`, 155 overflow headroom bits above `f64::MAX^2`).
The limb theorems cover the unsigned carry/borrow/negation loops and bit
extraction helpers. In `ExactSum.lean`, `E4` models the bounded-magnitude sign
checks used by `add_product` and `E6` models the `add_exact` merge as an ideal
checked signed-range test returning `none` on overflow; leaving `self` unchanged
on `Overflow` rollback is a property of the Rust implementation.

Ten competing hypotheses (`E1` through `E10`) are tested by sharp counterexamples,
general core Lean 4.31.0 theorems (no Mathlib, zero `sorry`), and exhaustive
finite `#guard` controls.

Build and verify (builds both `ExactSum` and `ExactSum.Limbs`):

```sh
cd proofs/tools/exact-sum && lake build
```

## Multi-limb `[u64; 68]` refinement (`ExactSum/Limbs.lean`)

Bridges the bit-vector superaccumulator model down to the radix-`2^64`
little-endian limb algorithms in `hce/src/exact_sum.rs` (17 additional theorems,
zero `sorry`):

- `evalLimbs_lt_pow`: radix-`R` little-endian limb evaluation range bound.
- `limbAdd_exact`, `limbAdd_mod_eq`: unsigned ripple-carry addition loop (`exact_sum.rs:155-175`, excluding the caller's signed overflow guard).
- `limbSub_exact`: unsigned ripple-borrow subtraction loop (`exact_sum.rs:178-198`, excluding the caller's signed overflow guard).
- `limbNeg_exact`, `limbNeg_mod_eq`: unsigned two's-complement limb negation loop (`exact_sum.rs:201-214`, `434-450`, excluding the caller's signed-minimum guard).
- `splitShiftedDouble_exact`, `evalLimbs_placed_double`: exact 3-limb split `(w0, w1, w2)` of `u128 << rem` placed at `word = shift / 64` (`exact_sum.rs:369-385`).
- `anyBitBelow_iff_mod_ne_zero`, `extractBits_exact`: exact total bit-range predicates matching `exact_sum.rs:512-544` within Rust's index bounds (`bit_index <= 4352` for `any_bit_below`; `lsb < 4352` and `1 <= width <= 64` for `extract_bits`).
- `cmpLimbsRev_exact`: MSB-to-LSB lexicographic limb comparison (`exact_sum.rs:461-467`).
- `encodePosF64BoundsLimbs_eq`, `to_f64_bounds_derived_bracket`, `to_f64_bounds_tight_bracket`: connects limb-level extraction (`extractBitsLimbs`, `anyBitBelowLimbs`) to `encodePosF64Bounds`, then derives both binary64 endpoint equations for positive magnitudes with caller-supplied `msb < 3172` (`2^msb <= mag < 2^(msb + 1)`) across subnormal, normal, and every value above `f64::MAX` (`(f64::MAX, +inf)` via `decodeF64Ext`) in `exact_sum.rs:308-334` (the `true_exp >= 1024` early return at `exact_sum.rs:300-306` handles `msb >= 3172`), plus a conditional finite-endpoint helper linking `roundShiftNE`.

## Hypotheses and verdicts

| ID | Hypothesis tested | Verdict | Witness or theorem |
| --- | --- | --- | --- |
| `E1` | IEEE-754 floating-point summation is order-independent and recovers small terms after cancellation. | **Refuted** | `e1_float_order_dependence_and_catastrophic_cancellation`, `e1_binary64_scale_cancellation`: `(2^53 + 1) + (-2^53) = 0 != 1`. |
| `E2` | Kahan compensated summation recovers exact sums of finite floats. | **Refuted** | `e2_kahan_compensated_summation_fails`: 3-scale `[1, 32, 1, -32]` (binary64 analogue `[1, 2^54, 1, -2^54]`) returns `0` vs exact `2` (100% error). |
| `E3` | Double rounding via 80-bit extended (`p=64`) preserves binary64 round-to-nearest-ties-to-even. | **Refuted** | `e3_double_rounding_80bit_to_64bit_fails`: `(1 + 2^-52) + 2^-53 - 2^-64` rounds directly to `1 + 2^-52` but double-rounds to `1 + 2 * 2^-52`. |
| `E4` | Sign-flip check (`!old_neg && new_neg`) catches every two's-complement add overflow. | **Refuted / Repaired** | `e4_sign_flip_check_fails_for_large_addend` (`W=8`, `64 + 192 -> 0`); `e4_addPosChecked_exact_of_small_addend` and `e4_subPosChecked_exact_of_small_addend` prove exact soundness and completeness whenever `d < 2^(W - 1)`. |
| `E5` | Two's-complement checked signed `negate` is total on all valid states. | **Refuted / Repaired** | `e5_negateChecked_exact`: asymmetric minimum `-2^(W - 1)` must fail (`none`) under checked signed negation, while every other state negates exactly (Rust's `abs_limbs` also rejects `-2^4351` via an explicit high-bit check as a Rust-side design choice even though `2^4351` fits in 68 unsigned limbs). |
| `E6` | Sequential `add` (or narrow-guard `delta` staging) is order-independent at accumulator extremes. | **Refuted / Repaired** | `e6_extremal_and_narrow_guard_order_dependence`; assuming an ideal checked signed merge, `e6_delta_staging_capacity_exact` proves `delta`-staging is order-independent (returning `some (acc + sum xs)` iff the final merge fits in signed width `W`, and `none` on overflow) whenever every term satisfies `|x| <= M` and `n * M < 2^(W - 1)`. |
| `E7` | Bit-level `round_bit` with `sticky` or `odd` matches exact mathematical nearest-even rounding. | **Proved** | `e7_bit_predicate_eq_roundShiftNE`, `e7_round_sticky_exact_nearest_even`: proves Rust's bit predicate equals `roundShiftNE`, globally minimizes distance to `k * 2^shift`, and breaks exact midpoints to even. |
| `E8` | Subnormal-to-normal carry or `trunc_bits + 1` outward bracketing breaks across IEEE-754 boundaries. | **Refuted / Proved** | `e8_ieee754_bit_step_strictly_increasing`, `e8_ieee754_bit_order_isomorphism`, `e8_extended_bit_step_strictly_increasing`, `e8_f64_max_to_posInf_bracket`, `e8_subnormal_carry_and_overflow_tie_witnesses`: `decodeF64Ext` is strictly increasing across every finite step and across `f64::MAX -> +inf`. |
| `E9` | Two's-complement limb comparison requires decoding or negation first. | **Refuted / Proved** | `e9_twos_complement_ord_exact`: sign-bit class plus unsigned MSB-to-LSB limb order equals exact signed integer order. |
| `E10` | `ExactSum64`'s 68-limb layout constants keep the three placed limb indices in bounds and maintain `d < 2^4351` headroom under the finite binary64 decoder bounds. | **Proved** | `e10_exact_sum_68_limb_bounds_safe`: given `manA, manB < 2^53` and `-1074 <= expA, expB <= 971`, proves `prod < 2^106 < 2^128`, `0 <= shift <= 4090`, `shift / 64 + 2 < 68`, and `prod * 2^shift < 2^4196 < 2^4351`. |
