import DiameterPairs.Lift
import DiameterPairs.MixedSelect
import DiameterPairs.MixedRank
import DiameterPairs.StableSizes

/-!
# A triple cover in high odd dimension

A vertex cannot have many non-neighbours in two different parts. Indeed
the minimum degree would leave it many neighbours in both, and we could
sample two mixed parts, whose combined affine ranks are too large.
Linearising the distance constraint then gives simultaneous common cores.
-/

open Filter
open scoped SimpleGraph

namespace Erdos223.CarrierOdd

variable {p : ℕ} {A : Finset (Point (2*p+1))}

private lemma one_exception (hp : 3 ≤ p) (D : Fin p → Finset ↥A)
    (hdis : ∀ i j, i ≠ j → Disjoint (D i) (D j))
    (B : ℕ) (hB : 1 ≤ B)
    (hbalance : ∀ i, A.card / p ≤ (D i).card + B)
    (hs : ∀ k, (6*p)*B+3 ≤ (D k).card)
    (hbad : ∀ i j, i ≠ j → ∀ x ∈ D i,
      ((D j).filter fun y => ¬ (diameterGraph A).Adj x y).card ≤ B)
    (q : ↥A) (hdeg : A.card ≤ (diameterGraph A).degree q + A.card / p + 3) :
    ∃ i : Fin p, ∀ j, j ≠ i →
      ((D j).filter fun x => ¬ (diameterGraph A).Adj q x).card ≤ (6*p+1)*B+6 := by
  classical
  let G := diameterGraph A
  let M (i : Fin p) := (D i).filter fun x => ¬ G.Adj q x
  let L := (6*p+1)*B+6
  by_cases he : ∃ i, L < (M i).card
  case neg =>
    exact ⟨⟨0, by omega⟩, fun j _ => le_of_not_gt fun h => he ⟨j, h⟩⟩
  obtain ⟨i, hi⟩ := he
  refine ⟨i, ?_⟩
  intro j hji
  change (M j).card ≤ L
  by_contra! hj
  have hsep : Disjoint (M i) (M j) :=
    (hdis i j hji.symm).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hno : Disjoint (M i ∪ M j) (G.neighborFinset q) := by
    refine Finset.disjoint_left.mpr ?_
    intro x hx hn
    have ha := (G.mem_neighborFinset q x).mp hn
    rcases Finset.mem_union.mp hx with h | h <;> exact (Finset.mem_filter.mp h).2 ha
  have hsum : (M i).card + (M j).card + G.degree q ≤ A.card := by
    have h := Finset.card_le_univ ((M i ∪ M j) ∪ G.neighborFinset q)
    rwa [Finset.card_union_of_disjoint hno, Finset.card_union_of_disjoint hsep,
      G.card_neighborFinset_eq_degree, Fintype.card_coe] at h
  change A.card ≤ G.degree q + A.card / p + 3 at hdeg
  have hm (k : Fin p) (hk : k = i ∨ k = j) :
      (6*p)*B+3 ≤ ((D k).filter fun x => G.Adj q x).card ∧ (6*p)*B+3 ≤ (M k).card := by
    have htot := Finset.card_filter_add_card_filter_not (s := D k) (fun x => G.Adj q x)
    change ((D k).filter fun x => G.Adj q x).card + (M k).card = (D k).card at htot
    have hb := hbalance k
    simp only [L, Nat.add_mul, one_mul] at hi hj
    rcases hk with rfl | rfl <;> omega
  obtain ⟨T, hbig, hc, hmix⟩ := mixed_select G D hdis B hB hbad hs q i j hm
  exact no_two_mixed hp q T hbig hc i j hji.symm hmix

/-- The same cross-complete triples work simultaneously for every vertex,
including exceptional vertices of the stable partition. -/
theorem stable_triple_cover (p : ℕ) (hp : 3 ≤ p) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n : ℕ in atTop,
      ∀ A : Finset (Point (2*p+1)), A.card = n →
      Stability.StablePartition (diameterGraph A) p ε →
      (∀ v, n ≤ (diameterGraph A).degree v + n / p + 3) →
      ∃ x : Fin p → Fin 3 → Point (2*p+1),
        (∀ i a, x i a ∈ A) ∧ (∀ i, Function.Injective (x i)) ∧
        (∀ {i j}, i ≠ j → ∀ a b, dist (x i a) (x j b) = 1) ∧
        ∀ q ∈ A, ∃ i : Fin p, ∀ j, j ≠ i → ∀ a, dist q (x j a) = 1 := by
  classical
  obtain ⟨ε, he, hs⟩ := stable_sizes p hp
  refine ⟨ε, he, ?_⟩
  filter_upwards [hs] with n hsize
  intro A hn P hdeg
  subst n
  obtain ⟨B, hB, hb, hlarge, hbad⟩ := hsize A rfl P
  let D (i : Fin p) := Stability.retainedFiber P.color P.exceptional i
  let G := diameterGraph A
  let L := (6*p+1)*B+6
  have hd (i j : Fin p) (hij : i ≠ j) : Disjoint (D i) (D j) := by
    refine Finset.disjoint_left.mpr ?_
    intro x hx hy
    have hi := ((Stability.mem_retainedFiber P.color P.exceptional i x).mp hx).1
    have hj := ((Stability.mem_retainedFiber P.color P.exceptional j x).mp hy).1
    exact hij (hi.symm.trans hj)
  have hD (i : Fin p) : (2*p+1+2) * L + ((6*p)*B+3) ≤ (D i).card := hlarge i
  have hmin (i : Fin p) : (6*p)*B+3 ≤ (D i).card :=
    le_trans (Nat.le_add_left _ _) (hD i)
  choose C hsub hC hall using fun i => common_core (D i) L
  have hc (i : Fin p) : (3*p)*B+3 ≤ (C i).card := by
    have hu := hD i
    have hv := hC i
    have hle := Nat.mul_le_mul_right B (show 3*p ≤ 6*p by omega)
    omega
  have hbC (i : Fin p) (_ : i ∈ Finset.univ) (j : Fin p) (_ : j ∈ Finset.univ)
      (hij : i ≠ j) (y : ↥A) (hy : y ∈ C i) :
      ((C j).filter fun z => ¬ G.Adj y z).card ≤ B :=
    (Finset.card_le_card (Finset.filter_subset_filter _ (hsub j))).trans
      (hbad i j hij y (hsub i hy))
  obtain ⟨T, hT, hcross, _⟩ :=
    exists_complete_on_finset_with_base G C Finset.univ ∅ (3*p) B 3
      (by simp [Nat.mul_comm]) (fun i _ => hc i) hbC (by simp)
  let e (i : Fin p) : Fin 3 ≃ {v // v ∈ T i} :=
    (Finset.equivFinOfCardEq (hT i (Finset.mem_univ _)).2).symm
  refine ⟨fun i a => (e i a).val.val, fun i a => (e i a).val.property, ?_, ?_, ?_⟩
  · intro i a b hab
    exact (e i).injective (Subtype.ext (Subtype.ext hab))
  · intro i j hij a b
    exact hcross i (Finset.mem_univ _) j (Finset.mem_univ _) hij
      _ (e i a).property _ (e j b).property
  · intro q hq
    obtain ⟨i, hi⟩ := one_exception hp D hd B hB hb hmin hbad ⟨q, hq⟩ (hdeg _)
    refine ⟨i, fun j hj a => ?_⟩
    exact hall j ⟨q, hq⟩ (hi j hj) _ ((hT j (Finset.mem_univ _)).1 (e j a).property)

end Erdos223.CarrierOdd
