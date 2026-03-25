import Mathlib

/-!
# Polynomial-size encoding of all cuts of small value in integer-valued symmetric submodular functions

Formalization of the paper by Sang-il Oum and Marek Sokołowski.

## Main definitions

* `IsConnectivityFn` — a connectivity function on a finite set V
* `IsInterpolation` — an interpolation of a connectivity function
* `IsSymmetricInterpolation` — a symmetric interpolation
-/

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A connectivity function on a finite set V is a function f : Finset V → ℤ that is
symmetric (f(X) = f(V \ X)), submodular (f(X) + f(Y) ≥ f(X ∪ Y) + f(X ∩ Y)),
and satisfies f(∅) = 0. -/
structure IsConnectivityFn (f : Finset V → ℤ) : Prop where
  symmetric : ∀ X : Finset V, f X = f (Finset.univ \ X)
  submodular : ∀ X Y : Finset V, f X + f Y ≥ f (X ∪ Y) + f (X ∩ Y)
  empty : f ∅ = 0

/-- An interpolation of a connectivity function f is a function f* on pairs (A, B) of
disjoint subsets satisfying:
(i) f*(X, V \ X) = f(X)
(ii) monotonicity: A ⊆ C, B ⊆ D, C ∩ D = ∅ implies f*(A, B) ≤ f*(C, D)
(iii) submodularity -/
structure IsInterpolation (f : Finset V → ℤ) (fstar : Finset V → Finset V → ℤ) : Prop where
  boundary : ∀ X : Finset V, fstar X (Finset.univ \ X) = f X
  monotone : ∀ A B C D : Finset V, Disjoint C D → A ⊆ C → B ⊆ D →
    fstar A B ≤ fstar C D
  submodular : ∀ A B C D : Finset V, Disjoint A B → Disjoint C D →
    fstar A B + fstar C D ≥ fstar (A ∩ C) (B ∪ D) + fstar (A ∪ C) (B ∩ D)

/-- A symmetric interpolation additionally satisfies f*(X, Y) = f*(Y, X). -/
structure IsSymmetricInterpolation (f : Finset V → ℤ) (fstar : Finset V → Finset V → ℤ)
    : Prop extends IsInterpolation f fstar where
  symm : ∀ A B : Finset V, fstar A B = fstar B A
