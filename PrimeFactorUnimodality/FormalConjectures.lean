/-
Copyright 2025 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
module

public import PrimeFactorUnimodality.Definitions.DivisibilityPredicate
public import PrimeFactorUnimodality.Proof.CompleteClassificationElementary

@[expose] public section

set_option autoImplicit false

/-!
# Formal Conjectures statements for Erdos problem 690

Adapted with permission from Erdos Problem a Day's Bridge690.lean, with
the count and mode transports from this project's MathDB submission.
The separate namespace avoids importing statement files with proof holes.
Definitions follow Formal Conjectures at 70ff9daba9339d32f1b828ba453acad1ed4defbb.
See the README for source links, credits and changes.
-/

open Filter

namespace PrimeFactorUnimodality.FormalConjectures

/-- Relative density in an initial segment, as in Formal Conjectures. -/
noncomputable abbrev partialDensity {b : Type*} [Preorder b] [LocallyFiniteOrderBot b]
    (S : Set b) (A : Set b := Set.univ) (x : b) : Real :=
  (Inter.inter (Inter.inter S A) (Set.Iio x)).ncard /
    (Inter.inter A (Set.Iio x)).ncard

/-- Natural density when the ambient set is the whole type. -/
def HasDensity {b : Type*} [Preorder b] [LocallyFiniteOrderBot b]
    (S : Set b) (a : Real) (A : Set b := Set.univ) : Prop :=
  Tendsto (fun x : b => partialDensity S A x) atTop (nhds a)

/-- Positive integers whose k-th smallest distinct prime divisor is p. -/
def kthPrimeFactorSet (k p : Nat) : Set Nat :=
  {n | And (0 < n) (And (Membership.mem n.primeFactors p)
    ((n.primeFactors.filter (fun q => q < p)).card = k - 1))}

/-- A prime mode with weak increase before it and weak decrease after it. -/
def IsUnimodalOnPrimes (f : Nat -> Real) : Prop :=
  Exists fun m : Nat => And m.Prime (And
    (forall p q : Nat, p.Prime -> q.Prime -> p <= q -> q <= m -> f p <= f q)
    (forall p q : Nat, p.Prime -> q.Prime -> m <= p -> p <= q -> f q <= f p))

theorem ncard_Iio_nat (n : Nat) : (Set.Iio n).ncard = n := by
  have h : Set.Iio n = ((Finset.range n : Finset Nat) : Set Nat) := by
    ext x
    simp
  rw [h, Set.ncard_coe_finset, Finset.card_range]

theorem naturalDensity_toSet {predicate : Nat -> Prop}
    [DecidablePred predicate] {density : Real}
    (h : HasNaturalDensity predicate density) :
    HasDensity {n | predicate n} density := by
  have counts (n : Nat) :
      (Inter.inter {x : Nat | predicate x} (Set.Iio n)).ncard =
        Nat.count predicate n := by
    rw [Nat.count_eq_card_filter_range]
    have hset : Inter.inter {x : Nat | predicate x} (Set.Iio n) =
        (((Finset.range n).filter predicate : Finset Nat) : Set Nat) := by
      ext x
      change Iff (And (predicate x) (x < n))
        (Membership.mem ((Finset.range n).filter predicate) x)
      simp only [Finset.mem_filter, Finset.mem_range, and_comm]
    rw [hset, Set.ncard_coe_finset]
  have partial_value (n : Nat) :
      partialDensity {x | predicate x} Set.univ n =
        (Nat.count predicate n : Real) / (n : Real) := by
    unfold partialDensity
    simp only [Set.inter_univ, Set.univ_inter]
    rw [counts n, ncard_Iio_nat]
  unfold HasNaturalDensity at h
  unfold HasDensity
  convert h using 1
  funext n
  exact partial_value n

theorem indexed_density (k i : Nat) :
    HasDensity (kthPrimeFactorSet k (primeAt i))
      (primeFactorDensity k i : Real) := by
  classical
  apply naturalDensity_toSet
    ((hasNaturalDensity_primeFactorDensity k i).congr ?_)
  intro n
  simp [IsKthDistinctPrimeFactor,
    Nat.mem_primeFactors, prime_primeAt, Nat.pos_iff_ne_zero, and_assoc,
    and_left_comm, and_comm]

theorem density_values {k : Nat} {d : Nat -> Real}
    (hd : forall p : Nat, p.Prime ->
      HasDensity (kthPrimeFactorSet k p) (d p)) (i : Nat) :
    d (primeAt i) = (primeFactorDensity k i : Real) := by
  exact tendsto_nhds_unique (hd (primeAt i) (prime_primeAt i))
    (indexed_density k i)

theorem unimodality_equivalence {k : Nat} {d : Nat -> Real}
    (hd : forall p : Nat, p.Prime ->
      HasDensity (kthPrimeFactorSet k p) (d p)) :
    Iff (IsUnimodalOnPrimes d) (IsUnimodal (primeFactorDensity k)) := by
  constructor
  next =>
    intro h
    let m := h.choose
    have hm := h.choose_spec
    let j := Nat.primeCounting' m
    have hj : primeAt j = m := primeAt_primeCounting' m hm.1
    refine Exists.intro j (And.intro ?_ ?_)
    next =>
      intro i hi
      have bound : primeAt (i + 1) <= m := by
        rw [<- hj]
        exact primeAt_strictMono.monotone (by omega)
      have step := hm.2.1 (primeAt i) (primeAt (i + 1))
        (prime_primeAt i) (prime_primeAt (i + 1))
        (primeAt_strictMono.monotone (by omega)) bound
      rw [density_values hd i, density_values hd (i + 1)] at step
      exact_mod_cast step
    next =>
      intro i hi
      have bound : m <= primeAt i := by
        rw [<- hj]
        exact primeAt_strictMono.monotone hi
      have step := hm.2.2 (primeAt i) (primeAt (i + 1))
        (prime_primeAt i) (prime_primeAt (i + 1)) bound
        (primeAt_strictMono.monotone (by omega))
      rw [density_values hd i, density_values hd (i + 1)] at step
      exact_mod_cast step
  next =>
    intro h
    let j := h.choose
    have hj := h.choose_spec
    have up : forall a b : Nat, a <= b -> b <= j ->
        primeFactorDensity k a <= primeFactorDensity k b := by
      intro a b hab
      induction b, hab using Nat.le_induction with
      | base => intro _; exact le_rfl
      | succ b hab ih =>
          intro hbj
          exact le_trans (ih (by omega)) (hj.1 b (by omega))
    have down : forall a b : Nat, a <= b -> j <= a ->
        primeFactorDensity k b <= primeFactorDensity k a := by
      intro a b hab
      induction b, hab using Nat.le_induction with
      | base => intro _; exact le_rfl
      | succ b hab ih =>
          intro hja
          exact le_trans (hj.2 b (by omega)) (ih hja)
    refine Exists.intro (primeAt j) (And.intro (prime_primeAt j) (And.intro ?_ ?_))
    next =>
      intro p q hp hq hpq hqj
      have hp' := primeAt_primeCounting' p hp
      have hq' := primeAt_primeCounting' q hq
      have indices : Nat.primeCounting' p <= Nat.primeCounting' q :=
        primeAt_strictMono.le_iff_le.mp (by simpa [hp', hq'] using hpq)
      have bound : Nat.primeCounting' q <= j :=
        primeAt_strictMono.le_iff_le.mp (by simpa [hq'] using hqj)
      have step := up _ _ indices bound
      have value_p := density_values hd (Nat.primeCounting' p)
      have value_q := density_values hd (Nat.primeCounting' q)
      rw [hp'] at value_p
      rw [hq'] at value_q
      rw [value_p, value_q]
      exact_mod_cast step
    next =>
      intro p q hp hq hjp hpq
      have hp' := primeAt_primeCounting' p hp
      have hq' := primeAt_primeCounting' q hq
      have indices : Nat.primeCounting' p <= Nat.primeCounting' q :=
        primeAt_strictMono.le_iff_le.mp (by simpa [hp', hq'] using hpq)
      have bound : j <= Nat.primeCounting' p :=
        primeAt_strictMono.le_iff_le.mp (by simpa [hp'] using hjp)
      have step := down _ _ indices bound
      have value_p := density_values hd (Nat.primeCounting' p)
      have value_q := density_values hd (Nat.primeCounting' q)
      rw [hp'] at value_p
      rw [hq'] at value_q
      rw [value_p, value_q]
      exact_mod_cast step

/-- The classification for every choice of the natural densities on primes. -/
theorem classification (k : Nat) (hk : 1 <= k) (d : Nat -> Real)
    (hd : forall p : Nat, p.Prime -> HasDensity (kthPrimeFactorSet k p) (d p)) :
    Iff (IsUnimodalOnPrimes d) (k <= 3) := by
  rw [unimodality_equivalence hd]
  exact completeClassification_elementary k hk

noncomputable def dens (k p : Nat) : Real :=
  (primeFactorDensity k (Nat.primeCounting' p) : Real)

theorem dens_ok (k : Nat) :
    forall p : Nat, p.Prime -> HasDensity (kthPrimeFactorSet k p) (dens k p) := by
  intro p hp
  have h := indexed_density k (Nat.primeCounting' p)
  rwa [primeAt_primeCounting' p hp] at h

/-- A counterexample at k = 4 answers the original universal question. -/
theorem erdos_690 :
    Not (forall k : Nat, 1 <= k -> forall d : Nat -> Real,
      (forall p : Nat, p.Prime -> HasDensity (kthPrimeFactorSet k p) (d p)) ->
        IsUnimodalOnPrimes d) := by
  intro h
  have := (classification 4 (by omega) (dens 4) (dens_ok 4)).mp
    (h 4 (by omega) _ (dens_ok 4))
  omega

theorem erdos_690.variants.hasDensity (k p : Nat) (_hk : 1 <= k) (hp : p.Prime) :
    Exists fun a : Real => HasDensity (kthPrimeFactorSet k p) a :=
  Exists.intro _ (dens_ok k p hp)

theorem erdos_690.variants.cambie_unimodal (k : Nat) (hk : 1 <= k) (hk' : k <= 3)
    (d : Nat -> Real)
    (hd : forall p : Nat, p.Prime -> HasDensity (kthPrimeFactorSet k p) (d p)) :
    IsUnimodalOnPrimes d :=
  (classification k hk d hd).mpr hk'

theorem erdos_690.variants.cambie_not_unimodal (k : Nat) (hk : 4 <= k) (_hk' : k <= 20)
    (d : Nat -> Real)
    (hd : forall p : Nat, p.Prime -> HasDensity (kthPrimeFactorSet k p) (d p)) :
    Not (IsUnimodalOnPrimes d) := by
  intro h
  have := (classification k (by omega) d hd).mp h
  omega

/-- The existential large-k question uses a universal quantifier over densities.
Instantiate it with the actual densities to exclude a vacuous answer. -/
theorem erdos_690.variants.large_k :
    Not (Exists fun k : Nat => And (21 <= k) (forall d : Nat -> Real,
      (forall p : Nat, p.Prime -> HasDensity (kthPrimeFactorSet k p) (d p)) ->
        IsUnimodalOnPrimes d)) := by
  intro h
  let k := h.choose
  have hk : 21 <= k := h.choose_spec.1
  have := (classification k (by omega) (dens k) (dens_ok k)).mp
    (h.choose_spec.2 _ (dens_ok k))
  omega

end PrimeFactorUnimodality.FormalConjectures
