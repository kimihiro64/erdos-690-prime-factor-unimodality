module

public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.NormNum
public import PrimeFactorUnimodality.Definitions.SelectionRow
public import PrimeFactorUnimodality.Helpers.FiniteCertificates.Generated.PrimePrefixes
public import PrimeFactorUnimodality.Helpers.FiniteCertificates.Generated.Row887
public import PrimeFactorUnimodality.Helpers.FiniteCertificates.Generated.Row907
public import PrimeFactorUnimodality.Helpers.Unimodality.Certificate
public import PrimeFactorUnimodality.Proof.FiniteRange.Generated.K16

@[expose] public section

set_option autoImplicit false
/-! Generated exact certificate for non-unimodality at `k = 17`. -/

namespace PrimeFactorUnimodality

set_option maxRecDepth 10000 in
set_option linter.unnecessarySeqFocus false in
private theorem consecutive887_907 : ConsecutivePrimes 887 907 := by
  refine ⟨by decide, by decide, by norm_num, ?_⟩
  intro m hmLeft hmRight
  interval_cases m <;> decide


set_option maxRecDepth 10000 in
set_option linter.unnecessarySeqFocus false in
private theorem consecutive907_911 : ConsecutivePrimes 907 911 := by
  refine ⟨by decide, by decide, by norm_num, ?_⟩
  intro m hmLeft hmRight
  interval_cases m <;> decide


set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
-- Exact trial division and coefficient evaluation require an enlarged deterministic budget.
/-- Exact strict-valley data proving non-unimodality for `k = 17`. -/
def k17ExplicitRatioValley : ExplicitRatioValleyCertificate 15 where
  descentPrime := 887
  descentNext := 907
  ascentPrime := 907
  ascentNext := 911
  descentConsecutive := consecutive887_907
  ascentConsecutive := consecutive907_911
  descentBeforeAscent := by norm_num
  ratioDefinedAtDescent := by
    apply le_trans (show 16 ≤ Nat.primeCounting' 54 by decide)
    exact Nat.monotone_primeCounting' (by norm_num)
  ratioDefinedAtAscent := by
    apply le_trans (show 16 ≤ Nat.primeCounting' 54 by decide)
    exact Nat.monotone_primeCounting' (by norm_num)
  descentRatio := by
    rw [densityRatio_perm primesBelow887_perm,
      densityRatio_eq_selectionNumerator_ratio primePrefix887
        primePrefix887_gt_one 16,
      ← selectionRowBounded_getD 18 primePrefix887 (16 - 1) (by omega),
      ← selectionRowBounded_getD 18 primePrefix887 16 (by omega),
      numericalRow887]
    norm_num
  ascentRatio := by
    rw [densityRatio_perm primesBelow907_perm,
      densityRatio_eq_selectionNumerator_ratio primePrefix907
        primePrefix907_gt_one 16,
      ← selectionRowBounded_getD 18 primePrefix907 (16 - 1) (by omega),
      ← selectionRowBounded_getD 18 primePrefix907 16 (by omega),
      numericalRow907]
    norm_num

theorem k17PrimeFactorDensity_not_isUnimodal :
    ¬ IsUnimodal (primeFactorDensity 17) := by
  simpa using k17ExplicitRatioValley.not_isUnimodal

end PrimeFactorUnimodality
