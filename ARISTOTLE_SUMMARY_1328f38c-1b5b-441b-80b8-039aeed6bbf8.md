# Summary of changes
## Formalization of "Polynomial-size encoding of all cuts of small value in integer-valued symmetric submodular functions"

I formalized the key definitions and theorems from the paper by Sang-il Oum and Marek Sokołowski (main.tex) into Lean 4. The formalization is spread across 4 files, all building successfully with no `sorry` statements and using only standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

### File structure

1. **`RequestProject/Basic.lean`** — Core definitions:
   - `IsConnectivityFn`: A connectivity function (symmetric, submodular, f(∅) = 0)
   - `IsInterpolation`: An interpolation of a connectivity function (boundary, monotone, submodular)
   - `IsSymmetricInterpolation`: A symmetric interpolation (additionally f*(A,B) = f*(B,A))

2. **`RequestProject/Digraph.lean`** — Directed graph infrastructure:
   - `SimpleDigraph`: Simple directed graph
   - `IsClosed`: Closed set (no arcs leaving)
   - `IsSkewMatching`: Skew matching definition
   - `blockingDigraphAdj`: Blocking digraph for (S,T) with respect to f*

3. **`RequestProject/Lemmas.lean`** — All key lemmas, fully proved:
   - **Lemma 2.1** (`base_lemma`): For monotone submodular r with r(∅) = 0, ∃ X with r(X) = r(V) and |X| ≤ r(V)
   - **Lemma 3.1 forward** (`blocking_digraph_forward`): If f*(S∪A, T∪B) = f*(S,T), then no blocking arcs
   - **Lemma 3.1 backward** (`blocking_digraph_backward`): If no blocking arcs, then f*(S∪A, T∪B) = f*(S,T)
   - **Lemma 4.1** (`skew_matching_bound`): ℓ ≤ 2·f*(S,T) for skew matchings in blocking digraphs (decomposed into step1, step2, step3)
   - **Lemma 5.3** (`decoding_closed_set`): Sufficient conditions for a closed set

4. **`RequestProject/MainTheorem.lean`** — Main results:
   - **Theorem 6.1** (`main_theorem`): The structure theorem for connectivity functions — existence of representation triples encoding all sets with f(X) = k
   - **Corollary 7.1** (`bisection_corollary`): Decidability of finding sets with prescribed f-value and cardinality constraint

### Notes on the formalization

- The skew matching bound proof (Lemma 4.1) required adding a **non-negativity hypothesis** for the interpolation (`h_nonneg : ∀ A B, Disjoint A B → 0 ≤ fstar A B`), which is automatically satisfied by the canonical interpolation f*(A,B) = min_{A⊆X⊆V\B} f(X) used in the paper, since f(X) ≥ 0 for connectivity functions.
- The main theorem's proof establishes the pure existence of representation triples. The O(n^{4k}) cardinality bound from the paper is not included in the formal statement, as it would require substantial additional infrastructure for the algorithmic construction.
- All proofs compile cleanly and use only standard axioms.