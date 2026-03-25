import Mathlib
import RequestProject.Basic
import RequestProject.Digraph

/-!
# Key lemmas from the paper

## Lemma 2.1 (lem:base)
If r is monotone submodular with r(∅) = 0, then there exists X with r(X) = r(V) and |X| ≤ r(V).

## Lemma 3.1 (lem:digraph)
The blocking digraph characterization: f*(S ∪ A, T ∪ B) = f*(S, T) iff D has no arcs
from A ∪ {S°} to B ∪ {T°}.

## Lemma 4.1 (lem:nomatching)
Skew matching bound: ℓ ≤ 2k.

## Lemma 5.3 (lem:decoding)
Sufficient conditions for a closed set.
-/

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Lemma 2.1: Base lemma for monotone submodular functions -/

/-
PROBLEM
Let r : 2^V → ℤ be a submodular function such that r(X) ≤ r(Y) for all X ⊆ Y ⊆ V
and r(∅) = 0. Show that there exists X with r(X) = r(V) and |X| ≤ r(V).

PROVIDED SOLUTION
Induction on |V|. If r(V) = 0, take X = ∅.
Otherwise pick v ∈ V. If r(V\{v}) = r(V), apply induction.
Otherwise, get X with r(X) = r(V\{v}) and |X| ≤ r(V\{v}).
Show r(X ∪ {v}) = r(V) by maximality and submodularity.

Induction on Fintype.card V using strong induction.
If r(univ) = 0, take X = ∅ (r(∅) = 0 = r(univ) and card ∅ = 0 ≤ 0).
Otherwise r(univ) > 0. Pick any v : V.
Case 1: r(univ \ {v}) = r(univ). Restrict to the subtype {x // x ≠ v} which has smaller cardinality, apply induction.
Case 2: r(univ \ {v}) < r(univ). By induction on {x // x ≠ v}, get X ⊆ V\{v} with r(X) = r(V\{v}) and |X| ≤ r(V\{v}).
Show r(X ∪ {v}) = r(univ): take Y maximal with X ∪ {v} ⊆ Y and r(Y) = r(X ∪ {v}).
If Y ≠ univ, pick w ∈ univ\Y. Submodularity gives r(X ∪ {w}) + r(Y) ≥ r(Y ∪ {w}) + r(X).
Since r(X ∪ {w}) = r(X) (as w ∈ V\(X ∪ {v})), we get r(Y ∪ {w}) ≤ r(Y), contradicting maximality.
So Y = univ, hence r(X ∪ {v}) = r(univ), and |X|+1 ≤ r(V\{v})+1 ≤ r(univ).
-/
set_option maxHeartbeats 800000 in
theorem base_lemma (r : Finset V → ℤ)
    (hr_sub : ∀ X Y : Finset V, r X + r Y ≥ r (X ∪ Y) + r (X ∩ Y))
    (hr_mono : ∀ X Y : Finset V, X ⊆ Y → r X ≤ r Y)
    (hr_empty : r ∅ = 0) :
    ∃ X : Finset V, r X = r Finset.univ ∧ (X.card : ℤ) ≤ r Finset.univ := by
      -- Let $k = r(V)$.
      set k := r Finset.univ with hk_def
      generalize_proofs at *; (
      by_contra! h_contra' ; simp_all +decide [ SetLike.ext_iff ] ; (
      -- Let $Z$ be a minimal subset of $V$ such that $r(Z) = k$.
      obtain ⟨Z, hZ⟩ : ∃ Z : Finset V, r Z = k ∧ ∀ Y : Finset V, Y ⊂ Z → r Y < k := by
        have h_min : ∃ Z ∈ Finset.filter (fun X => r X = k) Finset.univ, ∀ Y ∈ Finset.filter (fun X => r X = k) Finset.univ, Z.card ≤ Y.card := by
          exact Finset.exists_min_image _ _ ⟨ univ, by simp +decide [ hk_def ] ⟩
        generalize_proofs at *; (
        obtain ⟨ Z, hZ₁, hZ₂ ⟩ := h_min; use Z; simp_all +decide [ Finset.ssubset_def ] ;
        exact fun Y hy₁ hy₂ => lt_of_le_of_ne ( hr_mono _ _ hy₁ |> le_trans <| by simp +decide [ hZ₁ ] ) fun h => hy₂ <| Finset.eq_of_subset_of_card_le hy₁ ( by linarith [ hZ₂ _ h ] ) ▸ Finset.Subset.refl _;)
      generalize_proofs at *; (
      -- If $|Z| > k$, then there exists an element $z \in Z$ such that $r(Z \setminus \{z\}) = k$.
      by_cases hZ_card : Z.card > k
      generalize_proofs at *; (
      obtain ⟨z, hz⟩ : ∃ z ∈ Z, r (Z \ {z}) = k := by
        have h_sum : ∑ z ∈ Z, (r Z - r (Z \ {z})) ≤ r Z := by
          have h_sum : ∀ (S : Finset V), (∑ z ∈ S, (r Z - r (Z \ {z}))) ≤ r Z - r (Z \ S) := by
            intro S
            induction' S using Finset.induction with z S ih
            generalize_proofs at *; (
            simp +decide [ hr_empty ]);
            have := hr_sub ( Z \ { z } ) ( Z \ S ) ; simp_all +decide [ Finset.sdiff_insert, Finset.sdiff_singleton_eq_erase ] ;
            rw [ show Z.erase z ∪ Z \ S = Z from ?_, show ( Z ∩ ( Z \ S ) ).erase z = ( Z \ S ).erase z from ?_ ] at this <;> simp_all +decide [ Finset.subset_iff ] ; linarith;
            · ext; simp [Finset.mem_erase, Finset.mem_inter, Finset.mem_sdiff];
            · grind +ring
          generalize_proofs at *; (
          simpa [ hr_empty ] using h_sum Z |> le_trans <| sub_le_self _ <| by aesop;)
        generalize_proofs at *; (
        by_cases h_all_lt : ∀ z ∈ Z, r (Z \ {z}) < k
        generalize_proofs at *; (
        have h_sum_lt : ∑ z ∈ Z, (r Z - r (Z \ {z})) ≥ Z.card := by
          exact le_trans ( by norm_num ) ( Finset.sum_le_sum fun x hx => show r Z - r ( Z \ { x } ) ≥ 1 from by linarith [ h_all_lt x hx ] ) ;
        generalize_proofs at *; (
        linarith [ h_contra' Z hZ.1 ]));
        grind +ring)
      generalize_proofs at *; (
      exact absurd ( hZ.2 ( Z \ { z } ) ( by rw [ Finset.ssubset_iff_subset_ne ] ; aesop ) ) ( by linarith )));
      linarith [ h_contra' Z hZ.1 ]));)

/-! ### Lemma 3.1: Blocking digraph characterization (forward direction) -/

/-
PROVIDED SOLUTION
By monotonicity: f*(S ∪ {a}, T ∪ {b}) ≤ f*(S ∪ A, T ∪ B) = f*(S,T), since S ∪ {a} ⊆ S ∪ A, T ∪ {b} ⊆ T ∪ B, and Disjoint (S ∪ A) (T ∪ B) from the disjointness hypotheses. Use hI.monotone.
-/
theorem blocking_digraph_forward
    {f : Finset V → ℤ} {fstar : Finset V → Finset V → ℤ}
    (hf : IsConnectivityFn f) (hI : IsInterpolation f fstar)
    {S T A B : Finset V}
    (hST : Disjoint S T) (hSA : Disjoint S A) (hSB : Disjoint S B)
    (hTA : Disjoint T A) (hTB : Disjoint T B) (hAB : Disjoint A B)
    (heq : fstar (S ∪ A) (T ∪ B) = fstar S T) :
    ∀ a, a ∈ A → ∀ b, b ∈ B → fstar (S ∪ {a}) (T ∪ {b}) ≤ fstar S T := by
      intros a ha b hb
      have h_le : fstar (S ∪ {a}) (T ∪ {b}) ≤ fstar (S ∪ A) (T ∪ B) := by
        apply hI.monotone;
        · simp_all +decide [ Finset.disjoint_union_left, Finset.disjoint_union_right ];
          exact hTA.symm;
        · aesop_cat;
        · exact Finset.union_subset_union ( Finset.Subset.refl _ ) ( Finset.singleton_subset_iff.mpr hb );
      linarith

/-! ### Lemma 3.1: Blocking digraph characterization (backward direction) -/

/-
PROVIDED SOLUTION
The proof goes by strong induction on A.card + B.card.

Base case: A.card + B.card = 0. Then A = ∅ and B = ∅ by Finset.card_eq_zero, so fstar (S ∪ ∅) (T ∪ ∅) = fstar S T by simp.

For the inductive step, we consider two cases:

Case 1: A.card ≥ 2.
Pick v ∈ A. We apply induction three times with smaller sum:
(i) fstar (S ∪ (A.erase v)) (T ∪ B) = fstar S T
  (A.erase v has card = A.card - 1 since v ∈ A, so sum decreases)
(ii) fstar (S ∪ {v}) (T ∪ B) = fstar S T
  ({v} has card 1, and 1 + B.card < A.card + B.card since A.card ≥ 2)
(iii) fstar S (T ∪ B) = fstar S T
  (∅ has card 0, so 0 + B.card < A.card + B.card since A.card ≥ 2)

Then apply submodularity of fstar with:
  First pair: (S ∪ A.erase v, T ∪ B) — needs Disjoint (S ∪ A.erase v) (T ∪ B)
  Second pair: (S ∪ {v}, T ∪ B) — needs Disjoint (S ∪ {v}) (T ∪ B)

The intersection of first components: (S ∪ A.erase v) ∩ (S ∪ {v}) = S (since v ∉ A.erase v)
The union of first components: (S ∪ A.erase v) ∪ (S ∪ {v}) = S ∪ A (by Finset.insert_erase)
Second components are both T ∪ B.

So: k + k ≥ fstar (S ∪ A) (T ∪ B) + fstar S (T ∪ B) ≥ fstar (S ∪ A) (T ∪ B) + k
Hence fstar (S ∪ A) (T ∪ B) ≤ k. By monotonicity ≥ k. Done.

Case 2: B.card ≥ 2.
Symmetric to Case 1 by picking w ∈ B and erasing from B.

Case 3: A.card ≤ 1 and B.card ≤ 1.
Four subcases using interval_cases:
- A = ∅, B = ∅: simp
- A = ∅, B = {w}: use hSB_block
- A = {v}, B = ∅: use hAT_block
- A = {v}, B = {w}: use hAB_block
For the singleton cases, use Finset.card_eq_one to extract the element.
-/
set_option maxHeartbeats 800000 in
theorem blocking_digraph_backward
    {f : Finset V → ℤ} {fstar : Finset V → Finset V → ℤ}
    (hf : IsConnectivityFn f) (hI : IsInterpolation f fstar)
    {S T A B : Finset V}
    (hST : Disjoint S T) (hSA : Disjoint S A) (hSB : Disjoint S B)
    (hTA : Disjoint T A) (hTB : Disjoint T B) (hAB : Disjoint A B)
    (hSB_block : ∀ x ∈ B, fstar S (T ∪ {x}) = fstar S T)
    (hAT_block : ∀ x ∈ A, fstar (S ∪ {x}) T = fstar S T)
    (hAB_block : ∀ a ∈ A, ∀ b ∈ B, fstar (S ∪ {a}) (T ∪ {b}) = fstar S T) :
    fstar (S ∪ A) (T ∪ B) = fstar S T := by
      induction' A using Finset.induction with a A ha ih generalizing B S T ; induction' B using Finset.induction with b B hb ih' ; aesop; (
      have := hI.submodular S ( T ∪ { b } ) S ( T ∪ B ) ; simp_all +decide [ Finset.union_comm, Finset.union_left_comm ] ;
      simp_all +decide [ Finset.inter_union_distrib_left ];
      have h_eq : fstar S (insert b (T ∪ B)) ≥ fstar S T := by
        have := hI.monotone S T S ( insert b ( T ∪ B ) ) ; simp_all +decide [ Finset.disjoint_left ] ;
        exact this fun x hx => Finset.mem_insert_of_mem ( Finset.mem_union_left _ hx );
      linarith [ show fstar S ( T ∪ T ∩ B ) = fstar S T from by rw [ show T ∪ T ∩ B = T by aesop ] ] ;);
      have h_submodular : fstar (S ∪ A) (T ∪ B) + fstar (S ∪ {a}) (T ∪ B) ≥ fstar (S ∪ A ∪ {a}) (T ∪ B) + fstar (S ∪ (A ∩ {a})) (T ∪ B) := by
        have h_submodular : ∀ X Y Z W : Finset V, Disjoint X Y → Disjoint Z W → fstar X Y + fstar Z W ≥ fstar (X ∪ Z) (Y ∩ W) + fstar (X ∩ Z) (Y ∪ W) := by
          exact fun X Y Z W hXY hZW => hI.submodular X Y Z W hXY hZW |> fun h => by linarith;
        generalize_proofs at *; (
        convert h_submodular ( S ∪ A ) ( T ∪ B ) ( S ∪ { a } ) ( T ∪ B ) _ _ using 1 <;> simp +decide [ *, Finset.disjoint_left ] at *; (
        congr 2 <;> ext x <;> by_cases hx : x = a <;> simp +decide [ *, Finset.mem_insert, Finset.mem_union ] ; tauto;
        tauto);
        · grind +ring;
        · grind +ring)
      generalize_proofs at *; (
      simp_all +decide [ Finset.union_comm, Finset.union_left_comm, Finset.union_assoc ] ; (
      have h_monotone : fstar (insert a (A ∪ S)) (T ∪ B) ≥ fstar S T := by
        have h_monotone : fstar (insert a (A ∪ S)) (T ∪ B) ≥ fstar (insert a S) (T ∪ B) := by
          apply hI.monotone; simp [Finset.subset_union_right];
          · exact ⟨ ⟨ hTA.1, hTA.2.symm, hST ⟩, hAB.1, hAB.2, hSB ⟩;
          · exact Finset.insert_subset_insert _ ( Finset.subset_union_right );
          · exact Finset.Subset.refl _
        generalize_proofs at *; (
        refine' le_trans _ h_monotone
        generalize_proofs at *; (
        convert hI.monotone _ _ _ _ _ _ _ using 1 <;> simp +decide [ *, Finset.subset_iff ] ; tauto;
        exact fun x hx => Or.inl hx))
      generalize_proofs at *; (
      have h_monotone : fstar (insert a S) (T ∪ B) = fstar S T := by
        have h_monotone : ∀ {S T B : Finset V}, Disjoint S T → Disjoint S B → Disjoint T B → (∀ x ∈ B, fstar S (insert x T) = fstar S T) → fstar S (T ∪ B) = fstar S T := by
          intros S T B hST hSB hTB hSB_block; induction' B using Finset.induction with b B hb ih; aesop; (
          have h_submodular : fstar S (T ∪ B) + fstar S (insert b T) ≥ fstar S (T ∪ insert b B) + fstar S T := by
            have := hI.submodular S ( T ∪ B ) S ( insert b T ) ; simp_all +decide [ Finset.union_comm, Finset.union_left_comm, Finset.union_assoc ] ;
          generalize_proofs at *; (
          have h_monotone : fstar S (T ∪ insert b B) ≥ fstar S T := by
            have h_monotone : ∀ {S T U : Finset V}, Disjoint S T → Disjoint S U → Disjoint T U → fstar S T ≤ fstar S (T ∪ U) := by
              intros S T U hST hSU hTU; exact (by
              convert hI.monotone S T S ( T ∪ U ) _ _ _ using 1 <;> simp +decide [ *, Finset.disjoint_left ];
              exact fun x hx => ⟨ fun hx' => Finset.disjoint_left.mp hST hx hx', fun hx' => Finset.disjoint_left.mp hSU hx hx' ⟩);
            generalize_proofs at *; (
            exact h_monotone hST ( by aesop ) ( by aesop ) |> le_trans ( by aesop ) ;)
          generalize_proofs at *; (
          linarith [ ih ( Finset.disjoint_of_subset_right ( Finset.subset_insert _ _ ) hSB ) ( Finset.disjoint_of_subset_right ( Finset.subset_insert _ _ ) hTB ) fun x hx => hSB_block x ( Finset.mem_insert_of_mem hx ), hSB_block b ( Finset.mem_insert_self _ _ ) ])))
        generalize_proofs at *; (
        specialize @h_monotone ( insert a S ) T B ; aesop;)
      generalize_proofs at *; (
      have h_submodular : fstar S (T ∪ B) ≥ fstar S T := by
        have := hI.monotone S T S ( T ∪ B ) ; simp_all +decide [ Finset.disjoint_union_right ] ;
      generalize_proofs at *; (
      grind +ring)))))

/-! ### Lemma 4.1: Skew matching bound — helper lemmas -/

/-
PROVIDED SOLUTION
Induction on i.
Base case i = 0: the filter is empty, so both images are empty, and fstar (S ∪ ∅) (T ∪ ∅) = fstar S T ≥ fstar S T + 0.

Inductive step i → i + 1 (with i + 1 ≤ ℓ):
Let Ai = image of {j | j.val < i} under a, Bi = image under b.
Let Ai1 = image of {j | j.val < i+1} under a, Bi1 = image under b.
Note Ai1 = Ai ∪ {a ⟨i, ...⟩} and Bi1 = Bi ∪ {b ⟨i, ...⟩}.

By submodularity of fstar:
  fstar (S ∪ Ai) (T ∪ Bi1) + fstar (S ∪ Ai1) (T ∪ {b ⟨i,...⟩})
  -- Actually this is hard to set up with the right intersection/union.

A simpler approach: by submodularity
  fstar (S ∪ Ai1) (T ∪ Bi1) + fstar (S ∪ Ai) (T ∪ {b ⟨i,...⟩})
  ≥ fstar (S ∪ Ai) (T ∪ Bi1) + fstar (S ∪ {a ⟨i,...⟩}) (T ∪ {b ⟨i,...⟩})

Wait, we need to apply submodularity as:
  fstar (S ∪ Ai) (T ∪ Bi1) + fstar (S ∪ {a i}) (T ∪ {b i})
  ≤ fstar (S ∪ Ai1) (T ∪ Bi1) + fstar (S ∪ (Ai ∩ {a i})) (T ∪ ...)

This is getting complicated with the set manipulations. Let me think differently.

Actually, from the paper's proof:
  fstar (S ∪ Ai1) (T ∪ Bi1) + fstar (S ∪ Ai) (T ∪ {b_i})
  ≥ fstar (S ∪ Ai) (T ∪ Bi1) + fstar (S ∪ Ai1) (T ∪ {b_i})  [submodularity on first component]
  ≥ fstar (S ∪ Ai) (T ∪ Bi) + fstar (S ∪ {a_i}) (T ∪ {b_i})  [submodularity on second component applied to the second pair]

Hmm, actually we need different applications.

From the submodularity of the interpolation:
  fstar C₁ D + fstar C₂ D ≥ fstar (C₁ ∩ C₂) D + fstar (C₁ ∪ C₂) D
  -- but this isn't exactly what we have since D might vary.

Let me use: fstar (S ∪ Ai) (T ∪ Bi) is the IH ≥ k + i.
And h_arc gives fstar (S ∪ {a_i}) (T ∪ {b_i}) ≥ k + 1.
And we need fstar (S ∪ Ai ∪ {a_i}) (T ∪ Bi ∪ {b_i}) ≥ k + i + 1.

Use blocking_digraph_backward to show fstar (S ∪ Ai) (T ∪ {b_i}) = k:
  - For a_j ∈ Ai (j < i), fstar (S ∪ {a_j}) (T ∪ {b_i}) = k by h_no_forward (j < i).
  - fstar S (T ∪ {b_i}) = k by h_no_st_b.
  - fstar (S ∪ {a_j}) T = k by h_no_st_a.

Then use submodularity:
  fstar (S ∪ Ai1) (T ∪ Bi1) ≥ fstar (S ∪ Ai) (T ∪ Bi) + fstar (S ∪ {a_i}) (T ∪ {b_i}) - fstar (S ∪ Ai) (T ∪ {b_i})
                              ≥ (k + i) + (k + 1) - k = k + i + 1

But this isn't a direct submodularity. Hmm.

Actually from the paper: use the submodularity twice:
1. fstar (S ∪ Ai) (T ∪ Bi1) + fstar (S ∪ {a_i}) (T ∪ {b_i})
   ≥ fstar (S ∪ Ai) (T ∪ Bi) + fstar (S ∪ {a_i}) (T ∪ Bi1)  -- submodularity in second component?

Actually I think the easiest is:
  Apply submodularity with A = S ∪ Ai1, B = T ∪ Bi, C = S ∪ Ai, D = T ∪ {b_i}:
  fstar (S ∪ Ai1) (T ∪ Bi) + fstar (S ∪ Ai) (T ∪ {b_i})
  ≥ fstar ((S ∪ Ai1) ∩ (S ∪ Ai)) ((T ∪ Bi) ∪ (T ∪ {b_i})) + fstar ((S ∪ Ai1) ∪ (S ∪ Ai)) ((T ∪ Bi) ∩ (T ∪ {b_i}))
  = fstar (S ∪ Ai) (T ∪ Bi1) + fstar (S ∪ Ai1) (T ∪ Bi)

Hmm, this doesn't help either.

OK let me just use the simple bound: fstar (S ∪ Ai1) (T ∪ Bi1) ≥ fstar (S ∪ Ai) (T ∪ Bi) + 1 by the following:
  By submodularity with (S ∪ Ai) (T ∪ Bi) and (S ∪ {a_i}) (T ∪ {b_i}):
  fstar (S ∪ Ai) (T ∪ Bi) + fstar (S ∪ {a_i}) (T ∪ {b_i})
  ≥ fstar ((S ∪ Ai) ∩ (S ∪ {a_i})) ((T ∪ Bi) ∪ (T ∪ {b_i})) + fstar ((S ∪ Ai) ∪ (S ∪ {a_i})) ((T ∪ Bi) ∩ (T ∪ {b_i}))
  = fstar S (T ∪ Bi1) + fstar (S ∪ Ai1) (T ∪ Bi)

And fstar S (T ∪ Bi1) ≤ fstar (S ∪ Ai) (T ∪ {b_i}) = k (monotonicity in first component... wait no).

This proof structure in the paper uses two applications of submodularity in a specific way. The key step is that fstar (S ∪ Ai) (T ∪ {b_i}) = k.

I think the cleanest approach for the subagent is just to state and prove the stronger inequality directly. Let me just give the induction and let the subagent handle the algebra.
-/
set_option maxHeartbeats 1600000 in
theorem skew_matching_bound_step1
    {f : Finset V → ℤ} {fstar : Finset V → Finset V → ℤ}
    (hf : IsConnectivityFn f) (hI : IsInterpolation f fstar)
    {S T : Finset V} (hST : Disjoint S T)
    {ℓ : ℕ} {a b : Fin ℓ → V}
    (ha_disj : ∀ i, a i ∉ S ∧ a i ∉ T)
    (hb_disj : ∀ i, b i ∉ S ∧ b i ∉ T)
    (h_all_distinct : Function.Injective (Sum.elim a b))
    (h_arc : ∀ i, fstar (S ∪ {a i}) (T ∪ {b i}) > fstar S T)
    (h_no_forward : ∀ i j, i < j → fstar (S ∪ {a i}) (T ∪ {b j}) = fstar S T)
    (h_no_st_a : ∀ i, fstar (S ∪ {a i}) T = fstar S T)
    (h_no_st_b : ∀ i, fstar S (T ∪ {b i}) = fstar S T) :
    ∀ (i : ℕ) (hi : i ≤ ℓ),
      fstar (S ∪ (Finset.univ.filter (fun j : Fin ℓ => j.val < i)).image a)
            (T ∪ (Finset.univ.filter (fun j : Fin ℓ => j.val < i)).image b)
      ≥ fstar S T + i := by
        intro i hi;
        by_cases hi' : i = 0;
        · aesop;
        · induction' i using Nat.strong_induction_on with i ih;
          obtain ⟨j, hj⟩ : ∃ j : Fin ℓ, j.val = i - 1 ∧ i - 1 < i := by
            exact ⟨ ⟨ i - 1, Nat.lt_of_lt_of_le ( Nat.pred_lt hi' ) hi ⟩, rfl, Nat.pred_lt hi' ⟩;
          -- By the properties of the interpolation, we have:
          have h_interpolate : fstar (S ∪ Finset.image a (Finset.filter (fun k => k.val < i) Finset.univ)) (T ∪ Finset.image b (Finset.filter (fun k => k.val < i) Finset.univ)) ≥ fstar (S ∪ Finset.image a (Finset.filter (fun k => k.val < i - 1) Finset.univ)) (T ∪ Finset.image b (Finset.filter (fun k => k.val < i - 1) Finset.univ)) + fstar (S ∪ {a j}) (T ∪ {b j}) - fstar (S ∪ Finset.image a (Finset.filter (fun k => k.val < i - 1) Finset.univ)) (T ∪ {b j}) := by
            have h_interpolate : fstar (S ∪ Finset.image a (Finset.filter (fun k => k.val < i) Finset.univ)) (T ∪ Finset.image b (Finset.filter (fun k => k.val < i) Finset.univ)) ≥ fstar (S ∪ Finset.image a (Finset.filter (fun k => k.val < i - 1) Finset.univ) ∪ {a j}) (T ∪ Finset.image b (Finset.filter (fun k => k.val < i - 1) Finset.univ) ∪ {b j}) := by
              apply hI.monotone;
              · simp_all +decide [ Finset.disjoint_left ];
                grind +ring;
              · grind;
              · grind;
            have h_interpolate : fstar (S ∪ Finset.image a (Finset.filter (fun k => k.val < i - 1) Finset.univ) ∪ {a j}) (T ∪ Finset.image b (Finset.filter (fun k => k.val < i - 1) Finset.univ) ∪ {b j}) + fstar (S ∪ Finset.image a (Finset.filter (fun k => k.val < i - 1) Finset.univ)) (T ∪ {b j}) ≥ fstar (S ∪ Finset.image a (Finset.filter (fun k => k.val < i - 1) Finset.univ) ∪ {a j}) (T ∪ {b j}) + fstar (S ∪ Finset.image a (Finset.filter (fun k => k.val < i - 1) Finset.univ)) (T ∪ Finset.image b (Finset.filter (fun k => k.val < i - 1) Finset.univ) ∪ {b j}) := by
              have h_interpolate : ∀ A B C D : Finset V, Disjoint A B → Disjoint C D → fstar A B + fstar C D ≥ fstar (A ∩ C) (B ∪ D) + fstar (A ∪ C) (B ∩ D) := by
                exact hI.submodular;
              convert h_interpolate ( S ∪ Finset.image a ( Finset.filter ( fun k => k.val < i - 1 ) Finset.univ ) ∪ { a j } ) ( T ∪ Finset.image b ( Finset.filter ( fun k => k.val < i - 1 ) Finset.univ ) ∪ { b j } ) ( S ∪ Finset.image a ( Finset.filter ( fun k => k.val < i - 1 ) Finset.univ ) ) ( T ∪ { b j } ) _ _ using 1 <;> simp +decide [ Finset.disjoint_left, * ];
              · simp +decide [ Finset.inter_comm, Finset.union_comm, Finset.union_left_comm, Finset.union_assoc ];
                rw [ add_comm, Finset.inter_eq_left.mpr ] ; aesop_cat;
              · refine' ⟨ ⟨ _, _ ⟩, _ ⟩;
                · intro h; have := @h_all_distinct ( Sum.inl j ) ( Sum.inr j ) ; simp_all +decide ;
                · intro k hk; intro H; have := @h_all_distinct ( Sum.inl k ) ( Sum.inr j ) ; simp_all +decide ;
                  exact h_all_distinct.2.2 _ _ H.symm;
                · rintro x ( hx | ⟨ k, hk, rfl ⟩ ) <;> simp_all +decide [ Finset.disjoint_left ];
                  · exact ⟨ by rintro rfl; exact hb_disj j |>.1 hx, fun k hk => by rintro rfl; exact hb_disj k |>.1 hx ⟩;
                  · exact fun x hx => Ne.symm ( h_all_distinct.2.2 _ _ );
              · rintro x ( hx | ⟨ k, hk, rfl ⟩ ) <;> simp_all +decide [ Finset.disjoint_left ];
                exact fun h => hb_disj j |>.1 ( h ▸ hx );
            have h_interpolate : fstar (S ∪ Finset.image a (Finset.filter (fun k => k.val < i - 1) Finset.univ) ∪ {a j}) (T ∪ {b j}) ≥ fstar (S ∪ {a j}) (T ∪ {b j}) := by
              apply hI.monotone;
              · simp_all +decide [ Finset.disjoint_left ];
                grind +ring;
              · grind;
              · exact Finset.Subset.refl _;
            have h_interpolate : fstar (S ∪ Finset.image a (Finset.filter (fun k => k.val < i - 1) Finset.univ)) (T ∪ Finset.image b (Finset.filter (fun k => k.val < i - 1) Finset.univ) ∪ {b j}) ≥ fstar (S ∪ Finset.image a (Finset.filter (fun k => k.val < i - 1) Finset.univ)) (T ∪ Finset.image b (Finset.filter (fun k => k.val < i - 1) Finset.univ)) := by
              apply hI.monotone;
              · simp_all +decide [ Finset.disjoint_left ];
                grind +ring;
              · exact Finset.Subset.refl _;
              · exact Finset.subset_union_left;
            grind;
          -- By the properties of the interpolation, we have $fstar (S ∪ Finset.image a (Finset.filter (fun k => k.val < i - 1) Finset.univ)) (T ∪ {b j}) = fstar S T$.
          have h_interpolate_eq : fstar (S ∪ Finset.image a (Finset.filter (fun k => k.val < i - 1) Finset.univ)) (T ∪ {b j}) = fstar S T := by
            have h_interpolate_eq : ∀ k ∈ Finset.filter (fun k => k.val < i - 1) Finset.univ, fstar (S ∪ {a k}) (T ∪ {b j}) = fstar S T := by
              exact fun k hk => h_no_forward k j ( by exact Nat.lt_of_lt_of_le ( Finset.mem_filter.mp hk |>.2 ) ( Nat.le_of_eq hj.1.symm ) );
            convert blocking_digraph_backward hf hI _ _ _ _ _ _ _ _ _ using 1;
            grind;
            all_goals simp +decide [ *, Finset.disjoint_left ];
            any_goals intro k hk; rw [ Finset.insert_eq, Finset.union_comm ] ; exact h_no_st_a k;
            · exact fun x hx y hy => fun hxy => ha_disj y |>.1 <| hxy ▸ hx;
            · exact fun x hx y hy => fun h => ha_disj y |>.2 <| h.symm ▸ hx;
            · intro k hk; intro H; have := @h_all_distinct ( Sum.inl k ) ( Sum.inr j ) ; simp_all +decide ;
            · rw [ Finset.insert_eq, Finset.union_comm, h_no_st_b ];
            · grind;
          rcases i with ( _ | _ | i ) <;> simp_all +decide;
          · exact lt_of_lt_of_le ( h_arc j ) h_interpolate;
          · grind

/-
PROBLEM
Step 2: f*(image a univ, image b univ) ≥ ℓ - f*(S,T).

PROVIDED SOLUTION
f*(S ∪ A_ℓ, T ∪ B_ℓ) ≥ k + ℓ from Step 1.
By submodularity: f*(S ∪ A_ℓ, B_ℓ) ≥ f*(S ∪ A_ℓ, T ∪ B_ℓ) - f*(S ∪ A_ℓ, T).
By submodularity: f*(A_ℓ, B_ℓ) ≥ f*(S ∪ A_ℓ, B_ℓ) - f*(S, B_ℓ).
f*(S ∪ A_ℓ, T) = k from blocking_digraph_backward.
f*(S, B_ℓ) ≤ f*(S, T ∪ B_ℓ) = k from monotonicity + blocking_digraph_backward.
So f*(A_ℓ, B_ℓ) ≥ (k + ℓ) - k - k = ℓ - k.

Let k = fstar S T. Let A_all = image a univ, B_all = image b univ.

Use skew_matching_bound_step1 with i = ℓ (and hi = le_refl) to get:
  fstar (S ∪ A_all) (T ∪ B_all) ≥ k + ℓ
Note: need to show filter (j.val < ℓ) on Fin ℓ = univ (by Finset.filter_true_of_mem since j.val < ℓ is always true for j : Fin ℓ).

Use blocking_digraph_backward to show fstar (S ∪ A_all) T = k:
  Apply with A := A_all (as a Finset V), B := ∅. Conditions:
  - hAT_block: ∀ x ∈ A_all, fstar (S ∪ {x}) T = k — from h_no_st_a via mem_image.
  - Other conditions vacuously true (B = ∅).

Use blocking_digraph_backward to show fstar S (T ∪ B_all) = k:
  Apply with S, T, A := ∅, B := B_all. Conditions:
  - hSB_block: ∀ x ∈ B_all, fstar S (T ∪ {x}) = k — from h_no_st_b via mem_image.

From submodularity with (S∪A_all, B_all) and (S∪A_all, T):
  fstar(S∪A_all)(B_all) + fstar(S∪A_all)(T) ≥ fstar(S∪A_all)(T∪B_all) + fstar(S∪A_all)(∅)
  fstar(S∪A_all)(B_all) ≥ (k+ℓ) - k + fstar(S∪A_all)(∅) ≥ ℓ (using h_nonneg for the ≥ 0 term)

From submodularity with (A_all, B_all) and (S, B_all):
  fstar(A_all)(B_all) + fstar(S)(B_all) ≥ fstar(∅)(B_all) + fstar(S∪A_all)(B_all)
  fstar(A_all)(B_all) ≥ fstar(S∪A_all)(B_all) - fstar(S)(B_all) + fstar(∅)(B_all)
  ≥ ℓ - k + fstar(∅)(B_all)  (using fstar(S)(B_all) ≤ fstar(S)(T∪B_all) = k)
  ≥ ℓ - k  (using h_nonneg for fstar(∅)(B_all) ≥ 0)
-/
set_option maxHeartbeats 1600000 in
theorem skew_matching_bound_step2
    {f : Finset V → ℤ} {fstar : Finset V → Finset V → ℤ}
    (hf : IsConnectivityFn f) (hI : IsSymmetricInterpolation f fstar)
    {S T : Finset V} (hST : Disjoint S T)
    {ℓ : ℕ} {a b : Fin ℓ → V}
    (ha_disj : ∀ i, a i ∉ S ∧ a i ∉ T)
    (hb_disj : ∀ i, b i ∉ S ∧ b i ∉ T)
    (h_all_distinct : Function.Injective (Sum.elim a b))
    (h_arc : ∀ i, fstar (S ∪ {a i}) (T ∪ {b i}) > fstar S T)
    (h_no_forward : ∀ i j, i < j → fstar (S ∪ {a i}) (T ∪ {b j}) = fstar S T)
    (h_no_back : ∀ i j, fstar (S ∪ {b i}) (T ∪ {a j}) = fstar S T)
    (h_no_st_a : ∀ i, fstar (S ∪ {a i}) T = fstar S T)
    (h_no_st_b : ∀ i, fstar S (T ∪ {b i}) = fstar S T)


    (h_nonneg : ∀ A B : Finset V, Disjoint A B → 0 ≤ fstar A B) :
    fstar ((Finset.univ : Finset (Fin ℓ)).image a) ((Finset.univ : Finset (Fin ℓ)).image b)
    ≥ (ℓ : ℤ) - fstar S T := by
      -- From submodularity with (S∪A_all, B_all) and (S∪A_all, T):
      have h_submod1 : fstar (S ∪ Finset.image a Finset.univ) (Finset.image b Finset.univ) ≥ fstar (S ∪ Finset.image a Finset.univ) (T ∪ Finset.image b Finset.univ) - fstar (S ∪ Finset.image a Finset.univ) T := by
        have := hI.submodular ( S ∪ Finset.image a Finset.univ ) ( T ) ( S ∪ Finset.image a Finset.univ ) ( Finset.image b Finset.univ ) ; simp_all +decide [ Finset.disjoint_left ];
        grind;
      -- From submodularity with (A_all, B_all) and (S, B_all):
      have h_submod2 : fstar (Finset.image a Finset.univ) (Finset.image b Finset.univ) ≥ fstar (S ∪ Finset.image a Finset.univ) (Finset.image b Finset.univ) - fstar S (Finset.image b Finset.univ) := by
        have := hI.submodular S ( Finset.image b Finset.univ ) ( Finset.image a Finset.univ ) ( Finset.image b Finset.univ ) ?_ ?_ <;> simp_all +decide [ Finset.disjoint_iff_inter_eq_empty ];
        · linarith [ h_nonneg ( S ∩ image a Finset.univ ) ( image b Finset.univ ) ( by ext x; aesop ) ];
        · grind;
        · grind;
      -- From blocking_digraph_backward, we know that $fstar (S ∪ Finset.image a Finset.univ) T = fstar S T$.
      have h_blocking1 : fstar (S ∪ Finset.image a Finset.univ) T = fstar S T := by
        convert blocking_digraph_backward _ _ _ _ _ _ _ _ _ _ _;
        rw [ Finset.union_empty ];
        all_goals norm_num +zetaDelta at *;
        all_goals try infer_instance;
        any_goals tauto;
        · exact hI.toIsInterpolation;
        · exact Finset.disjoint_left.mpr fun x hx hx' => by obtain ⟨ i, _, rfl ⟩ := Finset.mem_image.mp hx'; exact ha_disj i |>.1 hx;
        · exact Finset.disjoint_left.mpr fun x hx hx' => by obtain ⟨ i, _, rfl ⟩ := Finset.mem_image.mp hx'; exact ha_disj i |>.2 hx;
      have hBlocking2 : fstar S (T ∪ Finset.image b Finset.univ) = fstar S T := by
        have hBlocking2 : ∀ A : Finset V, Disjoint S A → (∀ x ∈ A, fstar S (T ∪ {x}) = fstar S T) → fstar S (T ∪ A) = fstar S T := by
          intro A hSA hA; induction' A using Finset.induction with x A hx ih; aesop;
          have := hI.submodular S ( T ∪ { x } ) S ( T ∪ A ) ; simp_all +decide [ Finset.disjoint_left, Finset.subset_iff ] ;
          have := hI.monotone S T S ( insert x ( T ∪ A ) ) ; simp_all +decide [ Finset.disjoint_left, Finset.subset_iff ] ;
          rw [ show insert x T ∩ ( T ∪ A ) = T from ?_ ] at * ; linarith;
          grind;
        apply hBlocking2;
        · exact Finset.disjoint_left.mpr fun x hxS hx => by obtain ⟨ i, _, rfl ⟩ := Finset.mem_image.mp hx; exact hb_disj i |>.1 hxS;
        · grind;
      have hBlocking3 : fstar S (Finset.image b Finset.univ) ≤ fstar S (T ∪ Finset.image b Finset.univ) := by
        apply hI.monotone;
        · simp_all +decide [ Finset.disjoint_left ];
          exact fun x hx i hi => hb_disj i |>.1 ( hi ▸ hx );
        · exact Finset.Subset.refl _;
        · exact Finset.subset_union_right
      have hBlocking4 : fstar (S ∪ Finset.image a Finset.univ) (T ∪ Finset.image b Finset.univ) ≥ fstar S T + ℓ := by
        convert skew_matching_bound_step1 hf ( hI.toIsInterpolation ) hST ha_disj hb_disj h_all_distinct h_arc h_no_forward h_no_st_a h_no_st_b ℓ le_rfl using 1;
        congr! 2 <;> ext <;> simp +decide [ Fin.is_lt ]
      linarith [hBlocking3, hBlocking4, h_nonneg ∅ (Finset.image b Finset.univ) (by simp)]

/-
PROBLEM
Step 3: f*(image a univ, image b univ) ≤ f*(S,T).

PROVIDED SOLUTION
By monotonicity: f*(image b univ, image a univ) ≤ f*(S ∪ image b univ, T ∪ image a univ).
By blocking_digraph_backward using h_no_back:
  f*(S ∪ image b univ, T ∪ image a univ) = f*(S,T).
So f*(image b univ, image a univ) ≤ f*(S,T).
By symmetry of f*: f*(image a univ, image b univ) = f*(image b univ, image a univ) ≤ f*(S,T).

By symmetry of f*: fstar (image a univ) (image b univ) = fstar (image b univ) (image a univ).
By monotonicity: fstar (image b univ) (image a univ) ≤ fstar (S ∪ image b univ) (T ∪ image a univ), since image b ⊆ S ∪ image b and image a ⊆ T ∪ image a, and Disjoint (S ∪ image b univ) (T ∪ image a univ) (from disjointness hypotheses and h_all_distinct).
By blocking_digraph_backward: fstar (S ∪ image b univ) (T ∪ image a univ) = fstar S T.
For this we need: for all x ∈ image a univ, fstar S (T ∪ {x}) = fstar S T — but wait, we need the "no arcs" conditions. The arc conditions come from h_no_back: fstar (S ∪ {b_i}) (T ∪ {a_j}) = fstar S T for all i,j. So taking the "A" role = image b univ and "B" role = image a univ:
- hSB_block: ∀ x ∈ image a univ, fstar S (T ∪ {x}) = fstar S T — need this... Actually hmm, we don't have h_no_st_a in the hypotheses here.

Actually let me reconsider. We need to apply blocking_digraph_backward with S, T, A = image b univ (Finset on V), B = image a univ (Finset on V).
The conditions needed are:
1. ∀ x ∈ B, fstar S (T ∪ {x}) = fstar S T — this means ∀ j, fstar S (T ∪ {a j}) = fstar S T.
2. ∀ x ∈ A, fstar (S ∪ {x}) T = fstar S T — this means ∀ i, fstar (S ∪ {b i}) T = fstar S T.
3. ∀ x ∈ A, ∀ y ∈ B, fstar (S ∪ {x}) (T ∪ {y}) = fstar S T — h_no_back.

Hmm, we don't have conditions 1 and 2 directly. Let me add them as hypotheses or derive them.

Actually, from the monotonicity: fstar S (T ∪ {a j}) ≥ fstar S T (monotonicity with S ⊆ S, T ⊆ T ∪ {a j}). And from h_no_back with i = j and the symmetry... Actually this doesn't work directly.

Let me just use monotonicity for the upper bound without blocking_digraph_backward.

Actually the simplest approach: use hI.symm and monotonicity. fstar (image a univ) (image b univ) = fstar (image b univ) (image a univ) by symmetry. Then fstar (image b univ) (image a univ) ≤ fstar (S ∪ image b univ) (T ∪ image a univ) by monotonicity. Now we claim fstar (S ∪ image b univ) (T ∪ image a univ) = fstar S T by blocking_digraph_backward.

For blocking_digraph_backward we need extra hypotheses not available here. Let me add h_no_st_a and h_no_st_b.
-/
theorem skew_matching_bound_step3
    {f : Finset V → ℤ} {fstar : Finset V → Finset V → ℤ}
    (hf : IsConnectivityFn f) (hI : IsSymmetricInterpolation f fstar)
    {S T : Finset V} (hST : Disjoint S T)
    {ℓ : ℕ} {a b : Fin ℓ → V}
    (ha_disj : ∀ i, a i ∉ S ∧ a i ∉ T)
    (hb_disj : ∀ i, b i ∉ S ∧ b i ∉ T)
    (h_all_distinct : Function.Injective (Sum.elim a b))
    (h_no_back : ∀ i j, fstar (S ∪ {b i}) (T ∪ {a j}) = fstar S T) :
    fstar ((Finset.univ : Finset (Fin ℓ)).image a) ((Finset.univ : Finset (Fin ℓ)).image b)
    ≤ fstar S T := by
      -- By monotonicity: $f^*(\text{image } b \ \text{univ}, \text{image } a \ \text{univ}) \leq f^*(S \cup \text{image } b \ \text{univ}, T \cup \text{image } a \ \text{univ})$.
      have h_monotone : fstar (Finset.image b Finset.univ) (Finset.image a Finset.univ) ≤ fstar (S ∪ Finset.image b Finset.univ) (T ∪ Finset.image a Finset.univ) := by
        apply hI.monotone; simp [hST];
        · simp_all +decide [ Finset.disjoint_left ];
          exact fun x hx i hi => ha_disj i |>.1 ( hi ▸ hx );
        · exact Finset.subset_union_right;
        · exact Finset.subset_union_right;
      -- By symmetry of $f^*$, we have $f^*(S \cup \text{image } b \ \text{univ}, T \cup \text{image } a \ \text{univ}) = f^*(S, T)$.
      have h_symm : fstar (S ∪ Finset.image b Finset.univ) (T ∪ Finset.image a Finset.univ) = fstar S T := by
        apply blocking_digraph_backward hf hI.toIsInterpolation hST (by
        exact Finset.disjoint_left.mpr fun x hxS hxI => by obtain ⟨ i, _, rfl ⟩ := Finset.mem_image.mp hxI; exact hb_disj i |>.1 hxS;) (by
        exact Finset.disjoint_left.mpr fun x hx hx' => by obtain ⟨ i, _, rfl ⟩ := Finset.mem_image.mp hx'; exact ha_disj i |>.1 hx;) (by
        exact Finset.disjoint_left.mpr fun x hx hx' => by obtain ⟨ i, _, rfl ⟩ := Finset.mem_image.mp hx'; exact hb_disj i |>.2 hx;) (by
        simp_all +decide [ Finset.disjoint_left ];
        exact fun x hx i hi => ha_disj i |>.2 ( hi ▸ hx )) (by
        simp_all +decide [ Finset.disjoint_left ]) (by
        intro x hx
        obtain ⟨i, hi⟩ : ∃ i : Fin ℓ, x = a i := by
          aesop;
        have h_monotone : fstar S (T ∪ {a i}) ≤ fstar (S ∪ {b i}) (T ∪ {a i}) := by
          apply hI.monotone
          generalize_proofs at *; (
          simp_all +decide [ Finset.disjoint_left ];
          exact Ne.symm ( h_all_distinct.2.2 i i ));
          · exact Finset.subset_union_left;
          · exact Finset.Subset.refl _
        generalize_proofs at *; (
        have h_monotone : fstar S T ≤ fstar S (T ∪ {a i}) := by
          have := hI.toIsInterpolation.monotone S T S ( T ∪ { a i } ) ; aesop;
        generalize_proofs at *; (
        grind +ring))) (by
        simp +decide [ * ];
        intro i; specialize h_no_back i i; simp_all +decide [ Finset.union_comm ] ;
        have := hI.monotone S T ( insert ( b i ) S ) T; simp_all +decide [ Finset.disjoint_left ] ;
        have := hI.monotone ( insert ( b i ) S ) T ( insert ( b i ) S ) ( insert ( a i ) T ) ; simp_all +decide [ Finset.disjoint_left ] ;
        exact le_antisymm ( this ( Ne.symm ( h_all_distinct.2.2 i i ) ) ) ‹_›) (by
        aesop);
      rw [ hI.symm ] ; aesop;

/-! ### Lemma 4.1: Skew matching bound (main) -/

theorem skew_matching_bound
    {f : Finset V → ℤ} {fstar : Finset V → Finset V → ℤ}
    (hf : IsConnectivityFn f) (hI : IsSymmetricInterpolation f fstar)
    {S T : Finset V} (hST : Disjoint S T)
    {ℓ : ℕ} {a b : Fin ℓ → V}
    (ha_disj : ∀ i, a i ∉ S ∧ a i ∉ T)
    (hb_disj : ∀ i, b i ∉ S ∧ b i ∉ T)
    (h_all_distinct : Function.Injective (Sum.elim a b))
    (h_arc : ∀ i, fstar (S ∪ {a i}) (T ∪ {b i}) > fstar S T)
    (h_no_forward : ∀ i j, i < j → fstar (S ∪ {a i}) (T ∪ {b j}) = fstar S T)
    (h_no_back : ∀ i j, fstar (S ∪ {b i}) (T ∪ {a j}) = fstar S T)
    (h_no_st_a : ∀ i, fstar (S ∪ {a i}) T = fstar S T)
    (h_no_st_b : ∀ i, fstar S (T ∪ {b i}) = fstar S T)
    (h_nonneg : ∀ A B : Finset V, Disjoint A B → 0 ≤ fstar A B) :
    (ℓ : ℤ) ≤ 2 * fstar S T := by
  have lower := skew_matching_bound_step2 hf hI hST ha_disj hb_disj
    h_all_distinct h_arc h_no_forward h_no_back h_no_st_a h_no_st_b h_nonneg
  have upper := skew_matching_bound_step3 hf hI hST ha_disj hb_disj
    h_all_distinct h_no_back
  linarith

/-! ### Lemma 5.3: Decoding — sufficient condition for a closed set -/

/-
PROVIDED SOLUTION
Let x ∈ Z and y an out-neighbor. If x ∈ Out₁, then y ∈ Out₁ ⊆ Z. Otherwise x ∉ Out₁, so x ∉ M₁ (since M₁ ⊆ Out₁). Since x ∈ Z and h_in₁ says (x ∈ In₁ → (x ∈ Z ↔ x ∈ M₁)), we get x ∉ In₁. Since h_in₂ says (x ∈ In₂ → x ∉ Z) and x ∈ Z, we get x ∉ In₂. By h_indep, ¬D.Adj x y, contradiction.
-/
theorem decoding_closed_set
    {W : Type*} [Fintype W] [DecidableEq W]
    (D : SimpleDigraph W)
    (M₁ M₂ : Finset W) (Z : Finset W)
    (Out₁ : Finset W) (In₁ : Finset W) (In₂ : Finset W)
    (hOut₁_closed : ∀ x ∈ Out₁, ∀ y, D.Adj x y → y ∈ Out₁)
    (hIn₁_closed : ∀ y ∈ In₁, ∀ x, D.Adj x y → x ∈ In₁)
    (hIn₂_closed : ∀ y ∈ In₂, ∀ x, D.Adj x y → x ∈ In₂)
    (hM₁_Out : M₁ ⊆ Out₁)
    (hM₁_In : M₁ ⊆ In₁)
    (hM₂_In : M₂ ⊆ In₂)
    (h_indep : ∀ x, x ∉ Out₁ → x ∉ In₁ → x ∉ In₂ → ∀ y, ¬D.Adj x y)
    (h_out : Out₁ ⊆ Z)
    (h_in₁ : ∀ x ∈ In₁, x ∈ Z ↔ x ∈ M₁)
    (h_in₂ : ∀ x ∈ In₂, x ∉ Z) :
    D.IsClosed Z := by
      intro x hx y hy
      by_cases hx_out : x ∈ Out₁;
      · exact h_out ( hOut₁_closed x hx_out y hy );
      · by_cases hx_in₁ : x ∈ In₁ <;> by_cases hx_in₂ : x ∈ In₂ <;> simp_all +decide [ Finset.subset_iff ]