import Mathlib
import RequestProject.Basic

/-!
# Directed graphs, closed sets, and skew matchings

Definitions for blocking digraphs, closed sets, and skew matchings
used in the main structure theorem.
-/

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A simple directed graph on vertex type V. -/
structure SimpleDigraph (V : Type*) where
  Adj : V → V → Prop

namespace SimpleDigraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A set X of vertices is closed if there are no arcs leaving X.
That is, for every x ∈ X and y ∉ X, (x, y) is not an arc. -/
def IsClosed (D : SimpleDigraph V) (X : Finset V) : Prop :=
  ∀ x ∈ X, ∀ y, D.Adj x y → y ∈ X

/-- A skew matching of size ℓ is a sequence of arcs (a_i, b_i) where all a_i, b_i are
pairwise distinct, (a_i, b_i) is an arc, (a_i, b_j) is not an arc for i < j,
and (b_i, a_j) is not an arc for any i, j. -/
structure IsSkewMatching (D : SimpleDigraph V) (ℓ : ℕ) (a b : Fin ℓ → V) : Prop where
  all_distinct : Function.Injective (Sum.elim a b)
  arc : ∀ i, D.Adj (a i) (b i)
  no_forward : ∀ i j, i < j → ¬D.Adj (a i) (b j)
  no_back : ∀ i j, ¬D.Adj (b i) (a j)

/-- A digraph has no skew matching of size ≥ ℓ+1. -/
def NoSkewMatchingOfSize (D : SimpleDigraph V) (ℓ : ℕ) : Prop :=
  ∀ (a b : Fin (ℓ + 1) → V), ¬IsSkewMatching D (ℓ + 1) a b

end SimpleDigraph

/-- The blocking digraph for (S, T) with respect to an interpolation f*.
Vertices are V \ (S ∪ T) plus two special vertices S° and T°.
We model this using `Option V` where `none` represents a collapsed vertex,
but for simplicity we work with the arc conditions directly on V \ (S ∪ T). -/
noncomputable def blockingDigraphAdj (fstar : Finset V → Finset V → ℤ) (S T : Finset V)
    (k : ℤ) : (V ⊕ Bool) → (V ⊕ Bool) → Prop :=
  fun u v =>
    match u, v with
    -- S° → x: f*(S, T ∪ {x}) > k
    | Sum.inr true, Sum.inl x =>
        x ∉ S ∧ x ∉ T ∧ fstar S (T ∪ {x}) > k
    -- x → T°: f*(S ∪ {x}, T) > k
    | Sum.inl x, Sum.inr false =>
        x ∉ S ∧ x ∉ T ∧ fstar (S ∪ {x}) T > k
    -- x → y: f*(S ∪ {x}, T ∪ {y}) > k for distinct x, y ∈ V \ (S ∪ T)
    | Sum.inl x, Sum.inl y =>
        x ≠ y ∧ x ∉ S ∧ x ∉ T ∧ y ∉ S ∧ y ∉ T ∧
        fstar (S ∪ {x}) (T ∪ {y}) > k
    | _, _ => False
