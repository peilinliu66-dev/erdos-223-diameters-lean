import ErdosProblems.Erdos223.SevenCounterexample
import ErdosProblems.Erdos223.DiameterUnionDecomp

/-!
# Three circles of independently prescribed sizes in seven dimensions

The planar configurations, their embeddings, and the disjoint union formula
are from the imported Erdős 223 development. We solve the axis equations
with two independent outer radii, then count the three blocks directly.
-/

open scoped SimpleGraph

namespace Erdos223.SevenLower
open SevenCounterexample Finset

noncomputable section

/-- Split the axial separation in proportion to two squared-radius deficits. -/
private lemma split_deficits {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ∃ u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ u * (u + v) = x ∧ v * (u + v) = y := by
  rcases (add_nonneg hx hy).eq_or_lt with h | h
  · have hx0 : x = 0 := by linarith
    have hy0 : y = 0 := by linarith
    exact ⟨0, 0, le_rfl, le_rfl, by simp [hx0], by simp [hy0]⟩
  let t := Real.sqrt (x + y)
  have ht : 0 < t := Real.sqrt_pos.mpr h
  have hsq : t ^ 2 = x + y := Real.sq_sqrt h.le
  have split : x / t + y / t = t := by
    rw [← add_div, ← hsq, pow_two, mul_div_cancel_right₀ _ ht.ne']
  refine ⟨x / t, y / t, div_nonneg hx ht.le, div_nonneg hy ht.le, ?_, ?_⟩
  · rw [split, div_mul_cancel₀ _ ht.ne']
  · rw [split, div_mul_cancel₀ _ ht.ne']

/-- Place the outer centres at -u and v, and the middle one at zero.
Every cross distance is one by the last three equalities. -/
private lemma axis_data {p q : ℝ} (hp : p ^ 2 ≤ 1 / 2) (hq : q ^ 2 ≤ 1 / 2) :
    ∃ u v r : ℝ, 1 / Real.sqrt 2 ≤ r ∧
      p ^ 2 + q ^ 2 + (-u - v) ^ 2 = 1 ∧
      p ^ 2 + r ^ 2 + (-u - 0) ^ 2 = 1 ∧
      q ^ 2 + r ^ 2 + (v - 0) ^ 2 = 1 := by
  obtain ⟨u, v, hu, hv, h1, h2⟩ := split_deficits (sub_nonneg.mpr hp) (sub_nonneg.mpr hq)
  let r := Real.sqrt (1 / 2 + u * v)
  have hprod := mul_nonneg hu hv
  have hs : r ^ 2 = 1 / 2 + u * v := Real.sq_sqrt (by linarith)
  have hr : 1 / Real.sqrt 2 ≤ r := by
    have hsq : (1 / Real.sqrt (2 : ℝ)) ^ 2 = 1 / 2 := by
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have hr0 : 0 ≤ r := Real.sqrt_nonneg _
    nlinarith
  exact ⟨u, v, r, hr, by nlinarith, by nlinarith, by nlinarith⟩

private def placed (i : Fin 3) (z : ℝ) (A : Finset (Point 2)) : Finset (Point 7) :=
  A.image (embedCircle i z)

/-- A translated planar block retains its cardinality and diameter edges. -/
private lemma placed_data (i : Fin 3) (z : ℝ) (A : Finset (Point 2))
    (hA : IsDiameterOne A) :
    (placed i z A).card = A.card ∧ IsDiameterOne (placed i z A) ∧
      diameterPairCount A ≤ diameterPairCount (placed i z A) := by
  have hinj := embedCircle_injective i z
  refine ⟨card_image_of_injective _ hinj, ?_, ?_⟩
  · obtain ⟨upper, x, hx, y, hy, eq⟩ := isDiameterOne_iff.mp hA
    refine isDiameterOne_iff.mpr ⟨?_, embedCircle i z x, mem_image_of_mem _ hx,
      embedCircle i z y, mem_image_of_mem _ hy, (dist_embedCircle_same i z x y).trans eq⟩
    intro s hs t ht
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hs
    obtain ⟨b, hb, rfl⟩ := mem_image.mp ht
    rw [dist_embedCircle_same]
    exact upper a ha b hb
  · let copy : SimpleGraph.Copy (diameterGraph A) (diameterGraph (placed i z A)) :=
      { toHom := {
          toFun := fun x => ⟨embedCircle i z x.1, mem_image_of_mem _ x.2⟩
          map_rel' := by
            intro x y h
            exact (dist_embedCircle_same i z x.1 y.1).trans h }
        injective' := fun _ _ h => Subtype.ext (hinj (congrArg Subtype.val h)) }
    unfold diameterPairCount
    rw [SimpleGraph.edgeFinset_card, SimpleGraph.edgeFinset_card]
    exact Fintype.card_le_of_injective copy.mapEdgeSet copy.mapEdgeSet.injective

/-- Perpendicular planes and the axial equation give a complete bipartite
graph of unit distances, irrespective of how points are spaced on each circle. -/
private lemma cross_dist {i j : Fin 3} (hij : i ≠ j) {A B : Finset (Point 2)}
    {p q z w : ℝ} (hA : ∀ x ∈ A, dist x 0 = p) (hB : ∀ x ∈ B, dist x 0 = q)
    (h : p ^ 2 + q ^ 2 + (z - w) ^ 2 = 1) :
    ∀ x ∈ placed i z A, ∀ y ∈ placed j w B, dist x y = 1 := by
  intro x hx y hy
  obtain ⟨s, hs, rfl⟩ := mem_image.mp hx
  obtain ⟨t, ht, rfl⟩ := mem_image.mp hy
  have hsq := dist_embedCircle_cross_sq hij z w s t
  rw [← dist_zero_right s, ← dist_zero_right t, hA s hs, hB t ht, h] at hsq
  nlinarith [dist_nonneg (x := embedCircle i z s) (y := embedCircle j w t)]

/-- Join two sets at constant cross distance one. -/
private lemma join_data {A B : Finset (Point 7)}
    (hA : IsDiameterOne A) (hB : IsDiameterOne B)
    (cross : ∀ x ∈ A, ∀ y ∈ B, dist x y = 1) :
    (A ∪ B).card = A.card + B.card ∧ IsDiameterOne (A ∪ B) ∧
      diameterPairCount (A ∪ B) =
        diameterPairCount A + A.card * B.card + diameterPairCount B := by
  have dis : Disjoint A B := by
    refine disjoint_left.mpr fun x hx hy => ?_
    have h := cross x hx x hy
    simp at h
  refine ⟨card_union_of_disjoint dis, ?_, ?_⟩
  · obtain ⟨upper, a, ha, b, hb, heq⟩ := isDiameterOne_iff.mp hA
    refine isDiameterOne_iff.mpr ⟨?_, a, mem_union_left _ ha, b, mem_union_left _ hb, heq⟩
    intro x hx y hy
    rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
    · exact upper x hx y hy
    · exact (cross x hx y hy).le
    · exact (dist_comm x y).trans_le (cross y hy x hx).le
    · exact (isDiameterOne_iff.mp hB).1 x hx y hy
  · have all_edges : ((A.product B).filter fun e => dist e.1 e.2 = 1) = A.product B := by
      exact filter_eq_self.mpr fun e h => cross _ (mem_product.mp h).1 _ (mem_product.mp h).2
    have size : (A.product B).card = A.card * B.card := card_product A B
    rw [diameterPairCount_union_of_disjoint A B dis, all_edges, size]

/-- Independent outer sizes are admissible, with the usual loss of one edge
on each even outer polygon. The middle arc supplies one further edge. -/
theorem three_circle_lower {a b c : ℕ} (ha : 3 ≤ a) (hb : 3 ≤ b) (hc : 2 ≤ c) :
    a * b + (a + b) * c + cyclicDiameterAllowance a + cyclicDiameterAllowance b + 1 ≤
      f 7 (a + b + c) := by
  obtain ⟨A, p, ca, circleA, _, hp, diamA, edgesA⟩ := exists_activeCircleConfiguration a ha
  obtain ⟨B, q, cb, circleB, _, hq, diamB, edgesB⟩ := exists_activeCircleConfiguration b hb
  obtain ⟨u, v, r, hr, eqAB, eqAC, eqBC⟩ := axis_data hp hq
  let C := GenericArc.configuration r hc
  have circleC : ∀ x ∈ C, dist x 0 = r := GenericArc.on_circle hr hc
  have cc : C.card = c := GenericArc.card_configuration hr hc
  have edgesC : 1 ≤ diameterPairCount C := GenericArc.one_le_count hr hc
  obtain ⟨ca', da, ea⟩ := placed_data 0 (-u) A diamA
  obtain ⟨cb', db, eb⟩ := placed_data 2 v B diamB
  obtain ⟨cc', dc, ec⟩ := placed_data 1 0 C (GenericArc.isDiameterOne_configuration hr hc)
  have ab := cross_dist (by decide : (0 : Fin 3) ≠ 2) circleA circleB eqAB
  have ac := cross_dist (by decide : (0 : Fin 3) ≠ 1) circleA circleC eqAC
  have bc := cross_dist (by decide : (2 : Fin 3) ≠ 1) circleB circleC eqBC
  obtain ⟨cab, dab, eab⟩ := join_data da db ab
  obtain ⟨total, diam, pairs⟩ := join_data dab dc (by
    intro x hx
    exact (mem_union.mp hx).elim (ac x) (bc x))
  rw [cab, ca', cb', cc', ca, cb, cc] at total
  apply le_trans _ (diameterPairCount_le_f total diam)
  rw [pairs, eab, cab, ca', cb', cc', ca, cb, cc]
  omega

end
end Erdos223.SevenLower
