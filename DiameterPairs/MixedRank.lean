import ErdosProblems.Erdos223.CarrierOddLabeledExactCore
import ErdosProblems.Erdos223.CompleteBipartiteGeometry

/-!
# At most one mixed part in a complete multipartite configuration

Three points on a common sphere are affinely independent. A part containing
three neighbours of q and a non-neighbour must therefore have affine rank
at least three, since at rank two the three distances extend to the whole
part by cospherical transfer. Distinct parts have orthogonal directions.
-/

open scoped EuclideanGeometry RealInnerProductSpace SimpleGraph

namespace Erdos223.CarrierOdd

private def mixedPoints {d : ℕ} {A : Finset (Point d)} (T : Finset ↥A) : Set (Point d) :=
  Subtype.val '' (T : Set ↥A)

/-- A triple forces rank at least two. At equality, unit distance from
q to all three points extends to every point in the same part. -/
private theorem triple_rank_transfer {d : ℕ} {A : Finset (Point d)} (q : ↥A)
    {T U : Finset ↥A} (sub : U ⊆ T) (size : U.card = 3)
    (sphere : EuclideanGeometry.Cospherical (mixedPoints T)) :
    2 ≤ Module.finrank ℝ (affineSpan ℝ (mixedPoints T)).direction ∧
    (Module.finrank ℝ (affineSpan ℝ (mixedPoints T)).direction ≤ 2 →
      (∀ u ∈ U, (diameterGraph A).Adj q u) →
      ∀ x ∈ T, (diameterGraph A).Adj q x) := by
  let e : Fin 3 ≃ ↥U := (Finset.equivFinOfCardEq size).symm
  let a : Fin 3 → Point d := fun i => (e i).1.1
  have inj : Function.Injective a := by
    intro i j h
    exact e.injective (Subtype.ext (Subtype.ext h))
  have mem (i : Fin 3) : a i ∈ mixedPoints T := ⟨(e i).1, sub (e i).2, rfl⟩
  have inside : Set.range a ⊆ mixedPoints T := by
    rintro _ ⟨i, rfl⟩
    exact mem i
  have ai : AffineIndependent ℝ a := sphere.affineIndependent inside inj
  have incl := affineSpan_mono ℝ inside
  have rank : 2 ≤ Module.finrank ℝ (affineSpan ℝ (mixedPoints T)).direction := by
    have h := Submodule.finrank_mono (AffineSubspace.direction_le incl)
    rw [direction_affineSpan, ai.finrank_vectorSpan (n := 2) (by norm_num)] at h
    exact h
  refine ⟨rank, ?_⟩
  intro le2 adjacent x hx
  have eq := ai.affineSpan_eq_of_le_of_card_eq_finrank_add_one incl
    (by rw [le_antisymm le2 rank]; norm_num)
  have span : mixedPoints T ⊆ affineSpan ℝ (Set.range a) := by
    rw [eq]
    exact subset_affineSpan _ _
  have distA (i : Fin 3) : dist (a i) q.1 = 1 := by
    rw [dist_comm]
    exact adjacent (e i).1 (e i).2
  change dist q.1 x.1 = 1
  rw [dist_comm]
  exact dist_eq_of_cospherical_of_affineSpan_le_offspan (n := 2) a ai mem span sphere
    q.1 1 distA x.1 ⟨x, hx, rfl⟩

/-- The total affine rank of pairwise cross-unit parts is at most the
ambient dimension. -/
private theorem mixed_rank_budget {p d : ℕ} (W : Fin p → Submodule ℝ (Point d))
    (orth : Pairwise (fun i j => W i ⟂ W j)) :
    ∑ k, Module.finrank ℝ (W k) ≤ d := by
  have family : OrthogonalFamily ℝ (fun i => W i) (fun i => (W i).subtypeₗᵢ) :=
    OrthogonalFamily.of_pairwise orth
  have dim := (DFinsupp.lsum ℕ fun i => (W i).subtype).finrank_le_finrank_of_injective
    family.independent.dfinsupp_lsum_injective
  change Module.finrank ℝ (DirectSum (Fin p) fun i => W i) ≤
    Module.finrank ℝ (Point d) at dim
  rw [Module.finrank_directSum] at dim
  simpa [Point] using dim

/-- Two parts with both a triple of neighbours and a non-neighbour would
use at least 2p + 2 independent dimensions. -/
theorem no_two_mixed {p : ℕ} (hp : 3 ≤ p) {A : Finset (Point (2 * p + 1))}
    (q : ↥A) (T : Fin p → Finset (↥A)) (hbig : ∀ k, 3 ≤ (T k).card)
    (hc : ∀ i j, i ≠ j → ∀ x ∈ T i, ∀ y ∈ T j, (diameterGraph A).Adj x y)
    (i j : Fin p) (hij : i ≠ j)
    (hmix : ∀ k, k = i ∨ k = j →
      (∃ U ⊆ T k, U.card = 3 ∧ ∀ u ∈ U, (diameterGraph A).Adj q u) ∧
        ∃ u ∈ T k, ¬ (diameterGraph A).Adj q u) : False := by
  let W := fun k => (affineSpan ℝ (mixedPoints (T k))).direction
  have ne (k : Fin p) : (mixedPoints (T k)).Nonempty := by
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 3) (hbig k))
    exact ⟨x.1, x, hx, rfl⟩
  have cross (a b : Fin p) (hab : a ≠ b) :
      ∀ x ∈ mixedPoints (T a), ∀ y ∈ mixedPoints (T b), dist x y = 1 := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact hc a b hab x hx y hy
  have orth : Pairwise (fun a b => W a ⟂ W b) :=
    fun a b h => affineSpan_direction_isOrtho_of_cross_dist_eq (ne a) (ne b) 1 (cross a b h)
  have sphere (k : Fin p) : EuclideanGeometry.Cospherical (mixedPoints (T k)) := by
    let _ : Nontrivial (Fin p) :=
      Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_fin]; omega)
    obtain ⟨l, hl⟩ := exists_ne k
    obtain ⟨x, hx⟩ := ne l
    exact ⟨x, 1, fun y hy => cross k l hl.symm y hy x hx⟩
  have lower (k : Fin p) : 2 ≤ Module.finrank ℝ (W k) := by
    obtain ⟨U, sub, size⟩ := Finset.exists_subset_card_eq (hbig k)
    exact (triple_rank_transfer q sub size (sphere k)).1
  have high (k : Fin p) (hk : k = i ∨ k = j) : 3 ≤ Module.finrank ℝ (W k) := by
    obtain ⟨⟨U, sub, size, good⟩, x, hx, bad⟩ := hmix k hk
    by_contra! h
    have le2 : Module.finrank ℝ (W k) ≤ 2 := by omega
    exact bad ((triple_rank_transfer q sub size (sphere k)).2 le2 good x hx)
  have demand : 2 * p + 2 ≤ ∑ k, Module.finrank ℝ (W k) := by
    calc
      2 * p + 2 = ∑ k : Fin p, (2 + (if k = i then 1 else 0) + (if k = j then 1 else 0)) := by
        simp [Finset.sum_add_distrib, Nat.mul_comm]
      _ ≤ _ := by
        refine Finset.sum_le_sum fun k _ => ?_
        by_cases hki : k = i
        · simpa [hki, hij] using high k (.inl hki)
        by_cases hkj : k = j
        · simpa [hkj, hij.symm] using high k (.inr hkj)
        simpa [hki, hkj] using lower k
  have := demand.trans (mixed_rank_budget W orth)
  omega

end Erdos223.CarrierOdd
