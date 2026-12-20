/-
Copyright 2025 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Topology.Algebra.Order.Field

/-!
# Erdos problem 690, the natural-density classification

The positive integers counted at a prime have exactly k - 1 distinct prime
divisors below that prime. We compare their natural densities on both sides
of a prime mode, allowing equality. These are the definitions from Formal
Conjectures with ASCII notation and local names. See README for provenance.
-/

@[expose] public section

set_option autoImplicit false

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

/-- For positive indices, the density is unimodal exactly for indices 1 through 3. -/
theorem classification (k : Nat) (hk : 1 <= k) (d : Nat -> Real)
    (hd : forall p : Nat, p.Prime -> HasDensity (kthPrimeFactorSet k p) (d p)) :
    Iff (IsUnimodalOnPrimes d) (k <= 3) := by
  sorry

/-- The original question has a negative answer. The index 4 is a counterexample. -/
theorem erdos_690 :
    Not (forall k : Nat, 1 <= k -> forall d : Nat -> Real,
      (forall p : Nat, p.Prime -> HasDensity (kthPrimeFactorSet k p) (d p)) ->
        IsUnimodalOnPrimes d) := by
  sorry

/-- The natural density exists at each prime and each positive index. -/
theorem erdos_690.variants.hasDensity (k p : Nat) (_hk : 1 <= k) (hp : p.Prime) :
    Exists fun a : Real => HasDensity (kthPrimeFactorSet k p) a := by
  sorry

/-- The density is unimodal for indices 1 through 3. -/
theorem erdos_690.variants.cambie_unimodal (k : Nat) (hk : 1 <= k) (hk' : k <= 3)
    (d : Nat -> Real)
    (hd : forall p : Nat, p.Prime -> HasDensity (kthPrimeFactorSet k p) (d p)) :
    IsUnimodalOnPrimes d := by
  sorry

/-- The density fails to be unimodal for indices 4 through 20. -/
theorem erdos_690.variants.cambie_not_unimodal (k : Nat) (hk : 4 <= k) (_hk' : k <= 20)
    (d : Nat -> Real)
    (hd : forall p : Nat, p.Prime -> HasDensity (kthPrimeFactorSet k p) (d p)) :
    Not (IsUnimodalOnPrimes d) := by
  sorry

/-- No index at least 21 has the universal unimodality property. -/
theorem erdos_690.variants.large_k :
    Not (Exists fun k : Nat => And (21 <= k) (forall d : Nat -> Real,
      (forall p : Nat, p.Prime -> HasDensity (kthPrimeFactorSet k p) (d p)) ->
        IsUnimodalOnPrimes d)) := by
  sorry

end PrimeFactorUnimodality.FormalConjectures
