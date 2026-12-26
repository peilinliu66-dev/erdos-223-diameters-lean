import DiameterPairs.WeakGeometry

/-!
# The common-axis upper bound in odd dimension

The distinguished sphere uses the full local bound. For each other sphere,
adjoining an available pole bounds the local count by one plus the number
of points off its equator. Those extra terms disappear against the missing
cross pairs to the distinguished sphere. No restriction on the cardinality
or on the sizes of the parts is needed.
-/

namespace Erdos223.CarrierOdd

open Finset AssignmentIntegration
noncomputable section

variable {d p : ℕ}

/-- Counting all possible cross pairs over a disjoint union. The square
form avoids a choice of ordering on the set of parts. -/
private lemma union_bound (X : Fin p → Finset (Point d))
    (dis : ∀ i j : Fin p, i ≠ j → Disjoint (X i) (X j)) (I : Finset (Fin p)) :
    2 * diameterPairCount (I.biUnion X) + (∑ i ∈ I, (X i).card ^ 2) ≤
      (I.biUnion X).card ^ 2 + 2 * (∑ i ∈ I, diameterPairCount (X i)) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    have h := diameterPairCount_le_choose (∅ : Finset (Point d))
    simpa using h
  | @insert i I hi ih =>
    have disj : Disjoint (X i) (I.biUnion X) :=
      (disjoint_biUnion_right _ _ _).mpr fun j hj => dis i j (by rintro rfl; contradiction)
    have cross := (card_filter_le ((X i).product (I.biUnion X))
      (fun a => dist a.1 a.2 = 1)).trans_eq (card_product (X i) (I.biUnion X))
    rw [biUnion_insert, diameterPairCount_union_of_disjoint _ _ disj,
      card_union_of_disjoint disj, sum_insert hi, sum_insert hi]
    nlinarith only [ih, cross]

private lemma cross_squares (m : Fin p → ℕ) :
    2 * crossPairs m + (∑ i, m i ^ 2) = (∑ i, m i) ^ 2 := by
  rw [two_mul_crossPairs, orderedCross, ← sum_add_distrib, sq, Finset.sum_mul]
  apply sum_congr rfl
  intro i _
  rw [Finset.filter_ne, Finset.mul_sum, sq]
  exact sum_erase_add _ (fun j => m i * m j) (mem_univ i)

namespace Assignment

variable {A : Finset (Point d)} (Q : Assignment (p := p) A)

private lemma parts_disjoint (i j : Fin p) (hij : i ≠ j) :
    Disjoint (Q.partPoints i) (Q.partPoints j) := by
  refine disjoint_left.mpr fun x hi hj => ?_
  obtain ⟨_, he⟩ := Q.partPoints_mem hi
  obtain ⟨_, he'⟩ := Q.partPoints_mem hj
  exact hij (he.symm.trans he')

private lemma parts_away (r : Fin p) :
    (univ.erase r).biUnion Q.partPoints = Q.outsidePoints r := by
  classical
  ext x
  rw [mem_biUnion, Q.mem_outsidePoints_iff]
  constructor
  · rintro ⟨i, hi, hx⟩
    obtain ⟨ha, he⟩ := Q.partPoints_mem hx
    exact ⟨ha, he ▸ ne_of_mem_erase hi⟩
  · rintro ⟨ha, he⟩
    exact ⟨_, mem_erase.mpr ⟨he, mem_univ _⟩, mem_map.mpr
      ⟨⟨x, ha⟩, (mem_partFinset_iff Q).mpr rfl, rfl⟩⟩

/-- Account for the complete cross rectangles while leaving the missing
edges at r available for cancellation. -/
private lemma outside_bound (r : Fin p) :
    diameterPairCount (Q.outsidePoints r) +
      partCard Q r * (Q.outsidePoints r).card ≤
      crossPairs (partCard Q) + (∑ i ∈ univ.erase r, Q.localInsideCount i) := by
  have u := union_bound Q.partPoints Q.parts_disjoint (univ.erase r)
  rw [Q.parts_away] at u
  simp only [Q.card_partPoints] at u
  have s := cross_squares (partCard Q)
  rw [sum_partCard, ← sum_erase_add _ (fun i => partCard Q i ^ 2) (mem_univ r),
    ← Q.card_outsidePoints_add_partCard r] at s
  unfold localInsideCount
  nlinarith only [u, s]

private lemma local_sum (r : Fin p) (h : ∀ i : Fin p, i ≠ r →
    Q.localInsideCount i ≤ 1 + Q.offCount r * Q.offCount i) :
    (∑ i ∈ univ.erase r, Q.localInsideCount i) ≤
      (p - 1) + Q.offCount r * otherOffTotal Q.offCount r := by
  calc
    _ ≤ ∑ i ∈ univ.erase r, (1 + Q.offCount r * Q.offCount i) :=
      sum_le_sum fun i hi => h i (ne_of_mem_erase hi)
    _ = _ := by
      rw [sum_add_distrib, ← Finset.mul_sum]
      simp [otherOffTotal, card_erase_of_mem]

include Q in
theorem count_le (hp : 0 < p) (diam : IsDiameterOne A) :
    diameterPairCount A ≤ turanNumber p A.card + ceilQuot A.card p + (p - 1) := by
  obtain ⟨r, h⟩ := Q.local_bounds_away hp diam
  have outside := Q.outside_bound r
  have locals := Q.local_sum r h
  have sphere := Q.local_bound diam r
  have count := Q.old_edge_decomposition_add_cross_defect_from r
  apply le_trans _ (strongCarrierOptimization_distinguished p A.card hp
    (partCard Q) (sum_partCard Q) r)
  omega

end Assignment

/-- Sharp upper bound for a common-axis carrier with arbitrarily many points. -/
theorem weak_bound_of_pos (hp : 0 < p) (A : Finset (Point d))
    (diam : IsDiameterOne A) (h : IsWeakCarrierSet (p := p) A) :
    diameterPairCount A ≤ turanNumber p A.card + ceilQuot A.card p + (p - 1) := by
  obtain ⟨Q⟩ := exists_assignment_of_isWeakCarrierSet h
  exact Q.count_le hp diam

/-- Odd-dimensional specialization, with no large-cardinality hypothesis. -/
theorem weak_bound (hp : 3 ≤ p) (A : Finset (Point (2 * p + 1)))
    (diam : IsDiameterOne A) (h : IsWeakCarrierSet (p := p) A) :
    diameterPairCount A ≤ turanNumber p A.card + ceilQuot A.card p + (p - 1) :=
  weak_bound_of_pos (by omega) A diam h

end
end Erdos223.CarrierOdd
