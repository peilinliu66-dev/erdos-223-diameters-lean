import DiameterPairs.SevenArith
import ErdosProblems.Erdos223.LocalSphere
import ErdosProblems.Erdos223.DiameterUnionDecomp
import ErdosProblems.Erdos223.CarrierOdd

/-!
# Seven-dimensional configurations covered by three circles

The circles need not be concentric. One large radius limits the
corresponding part to a single unit chord. In each of the other
parts an even number of vertices saves one edge.
-/

namespace Erdos223

open Finset CarrierOdd

private theorem outer_chords {S : Finset (Point 7)} {c : Point 7}
    {r : ℝ} {P : AffineSubspace ℝ (Point 7)}
    (hs : S.Nonempty) (circle : LocalCircle.IsOnCircle S c r P)
    (hd : ∀ u ∈ S, ∀ v ∈ S, dist u v ≤ 1) :
    diameterPairCount S + (if Even S.card then 1 else 0) ≤ S.card := by
  split_ifs with h
  · have positive := card_pos.mpr hs
    by_cases e : diameterPairCount S = 0
    · omega
    have diam := LocalSphere.isDiameterOne_of_diameterPairCount_pos_of_dist_le
      hd (Nat.pos_of_ne_zero e)
    have count := LocalCircle.diameterPairCount_le_card_sub_one_of_even diam circle h
    omega
  · exact LocalCircle.diameterPairCount_le_card circle

private theorem middle_chord {S : Finset (Point 7)} {c : Point 7}
    {r : ℝ} {P : AffineSubspace ℝ (Point 7)}
    (hs : S.Nonempty) (circle : LocalCircle.IsOnCircle S c r P)
    (large : 1 / 2 < r ^ 2)
    (hd : ∀ u ∈ S, ∀ v ∈ S, dist u v ≤ 1) :
    diameterPairCount S ≤ 1 := by
  obtain ⟨x, hx⟩ := hs
  have hr : 0 ≤ r := by rw [← circle.dist_center hx]; exact dist_nonneg
  have threshold : (1 / Real.sqrt 3 : ℝ)^2 = 1 / 3 := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  have big : 1 / Real.sqrt 3 < r := by
    by_contra! le
    have hn := (sq_le_sq₀ hr (show (0 : ℝ) ≤ 1 / Real.sqrt 3 by positivity)).mpr le
    linarith
  exact LocalSphere.diameterPairCount_circle_le_one_of_radius_gt_of_dist_le circle big hd

private theorem pair_union_bound {X Y : Finset (Point 7)} (h : Disjoint X Y) :
    diameterPairCount (X ∪ Y) ≤
      diameterPairCount X + X.card * Y.card + diameterPairCount Y := by
  classical
  rw [diameterPairCount_union_of_disjoint _ _ h, ← card_product]
  exact Nat.add_le_add_right (Nat.add_le_add_left (card_filter_le _ _) _) _

private theorem large_last {A X Y Z : Finset (Point 7)}
    {x y z : Point 7} {rx ry rz : ℝ}
    {P Q R : AffineSubspace ℝ (Point 7)}
    (part : A = X ∪ Y ∪ Z)
    (dxy : Disjoint X Y) (dxz : Disjoint X Z) (dyz : Disjoint Y Z)
    (hx : X.Nonempty) (hy : Y.Nonempty) (hz : Z.Nonempty)
    (cx : LocalCircle.IsOnCircle X x rx P)
    (cy : LocalCircle.IsOnCircle Y y ry Q)
    (cz : LocalCircle.IsOnCircle Z z rz R)
    (large : 1 / 2 < rz ^ 2)
    (hd : ∀ u ∈ A, ∀ v ∈ A, dist u v ≤ 1) :
    diameterPairCount A ≤ sevenValue A.card := by
  subst A
  have dist_sub {S : Finset (Point 7)} (h : S ⊆ X ∪ Y ∪ Z) :
      ∀ u ∈ S, ∀ v ∈ S, dist u v ≤ 1 := fun u hu v hv => hd u (h hu) v (h hv)
  have bx := outer_chords hx cx (dist_sub (subset_union_left.trans subset_union_left))
  have by' := outer_chords hy cy (dist_sub (subset_union_right.trans subset_union_left))
  have bz := middle_chord hz cz large (dist_sub subset_union_right)
  have split := disjoint_union_left.mpr ⟨dxz, dyz⟩
  have bxy := pair_union_bound dxy
  have bxyz := pair_union_bound split
  have arith := seven_upper_arith X.card Y.card Z.card
    (card_pos.mpr hx) (card_pos.mpr hy) (card_pos.mpr hz)
  rw [card_union_of_disjoint split, card_union_of_disjoint dxy]
  rw [card_union_of_disjoint dxy] at bxyz
  omega

/-- Three nonempty circles, with at least one squared radius above one half,
satisfy the proposed sharp upper bound in ambient dimension seven. -/
theorem seven_circle_upper {A X Y Z : Finset (Point 7)}
    {x y z : Point 7} {rx ry rz : ℝ}
    {P Q R : AffineSubspace ℝ (Point 7)}
    (part : A = X ∪ Y ∪ Z)
    (dxy : Disjoint X Y) (dxz : Disjoint X Z) (dyz : Disjoint Y Z)
    (hx : X.Nonempty) (hy : Y.Nonempty) (hz : Z.Nonempty)
    (cx : LocalCircle.IsOnCircle X x rx P)
    (cy : LocalCircle.IsOnCircle Y y ry Q)
    (cz : LocalCircle.IsOnCircle Z z rz R)
    (large : 1 / 2 < rx ^ 2 ∨ 1 / 2 < ry ^ 2 ∨ 1 / 2 < rz ^ 2)
    (hd : ∀ u ∈ A, ∀ v ∈ A, dist u v ≤ 1) :
    diameterPairCount A ≤ sevenValue A.card := by
  rcases large with h | h | h
  · have perm : A = Y ∪ Z ∪ X := by rw [part]; ac_rfl
    exact large_last perm dyz dxy.symm dxz.symm hy hz hx cy cz cx h hd
  · have perm : A = X ∪ Z ∪ Y := by rw [part]; ac_rfl
    exact large_last perm dxz dxy dyz.symm hx hz hy cx cz cy h hd
  · exact large_last part dxy dxz dyz hx hy hz cx cy cz h hd

/-- The two horizontal coordinates in one block span a plane, also after
applying the ambient orthogonal change of coordinates. -/
private theorem horizontal_plane (coord : Point 7 ≃ₗᵢ[ℝ] Point 7) (i : Fin 3) :
    ∃ U : Submodule ℝ (Point 7), Module.finrank ℝ U = 2 ∧
      ∀ u : Point 7, InAxisPlane i u → u (axisIndex 3) = 0 → coord u ∈ U := by
  let a : Fin 7 := planeFirst 3 i
  let b : Fin 7 := planeSecond 3 i
  have hab : a ≠ b := planeFirst_ne_planeSecond 3 i i
  let idx : Fin 2 → Fin 7 := ![a, b]
  have inj : Function.Injective idx := by
    intro j k h
    fin_cases j <;> fin_cases k <;> simp [idx, hab, hab.symm] at *
  let e (j : Fin 7) := EuclideanSpace.single j (1 : ℝ)
  let v (j : Fin 2) := coord (e (idx j))
  have hv : LinearIndependent ℝ v := by
    have hb := ((EuclideanSpace.basisFun (Fin 7) ℝ).toBasis.map
      coord.toLinearEquiv).linearIndependent.comp idx inj
    simpa [v, e, Function.comp_def, EuclideanSpace.basisFun_apply] using hb
  let U := Submodule.span ℝ (Set.range v)
  refine ⟨U, ?_, ?_⟩
  · rw [show U = Submodule.span ℝ (Set.range v) from rfl, finrank_span_eq_card hv]
    simp
  · intro u supp axis
    have split : u = u a • e a + u b • e b := by
      ext j
      by_cases hja : j = a
      · subst j
        simp [e, hab]
      by_cases hjb : j = b
      · subst j
        simp [e, hab.symm]
      have hj : u j = 0 := by
        by_cases ha : j = axisIndex 3
        · exact ha ▸ axis
        · exact supp j hja hjb ha
      simp [e, hja, hjb, hj]
    have h0 : coord (e a) ∈ U := Submodule.subset_span ⟨0, rfl⟩
    have h1 : coord (e b) ∈ U := Submodule.subset_span ⟨1, rfl⟩
    rw [split, map_add, map_smul, map_smul]
    exact U.add_mem (U.smul_mem _ h0) (U.smul_mem _ h1)

/-- Removing the axis coordinate of each point leaves its displacement
from the centre, with squared norm equal to the prescribed squared radius. -/
private theorem axis_circle (S : Finset (Point 7)) (baseCenter : Point 7)
    (coord : Point 7 ≃ₗᵢ[ℝ] Point 7) (i : Fin 3) (z r : ℝ)
    (hs : ∀ q ∈ S, InAxisPlane i (coord.symm (q - baseCenter)) ∧
      coord.symm (q - baseCenter) (axisIndex 3) = z ∧
      ‖coord.symm (q - baseCenter)‖ ^ 2 = r + z ^ 2) :
    ∃ (c : Point 7) (P : AffineSubspace ℝ (Point 7)),
      LocalCircle.IsOnCircle S c (Real.sqrt r) P := by
  obtain ⟨U, rank, inside⟩ := horizontal_plane coord i
  let e : Point 7 := axisVector 3 z
  let c := baseCenter + coord e
  refine ⟨c, AffineSubspace.mk' c U, ?_, AffineSubspace.self_mem_mk' _ _, ?_⟩
  · rw [AffineSubspace.direction_mk']
    exact rank
  intro q hq
  obtain ⟨supp, axis, len⟩ := hs q hq
  let u := coord.symm (q - baseCenter)
  have eq : q - c = coord (u - e) := by
    rw [map_sub]
    dsimp [u, c]
    rw [coord.apply_symm_apply]
    abel
  constructor
  · rw [AffineSubspace.mem_mk']
    change q - c ∈ U
    rw [eq]
    apply inside
    · intro j h₁ h₂ h₃
      have h : u j = 0 := supp j h₁ h₂ h₃
      rw [PiLp.sub_apply, h]
      simp [e, axisVector_apply, h₃]
    · have ax : u (axisIndex 3) = z := axis
      rw [PiLp.sub_apply, ax]
      simp [e, axisVector_apply]
  · have he : ‖e‖ ^ 2 = z ^ 2 := by
      dsimp [e, axisVector]
      rw [PiLp.norm_single, Real.norm_eq_abs, sq_abs]
    have dot : inner ℝ u e = z * z := by
      dsimp [e, axisVector]
      rw [EuclideanSpace.inner_single_right]
      simp [show u (axisIndex 3) = z from axis]
    have hu : ‖u‖ ^ 2 = r + z ^ 2 := len
    have radius : dist q c ^ 2 = r := by
      rw [dist_eq_norm, eq, coord.norm_map, norm_sub_sq_real, hu, he, dot]
      ring
    exact (Real.sqrt_sq dist_nonneg).symm.trans (congrArg Real.sqrt radius)

/-- A shifted three-height certificate in the standard coordinate model.
The parameters r are squared radii. Injectivity of the heights gives a
disjoint decomposition with no choice of a part at an intersection. -/
theorem seven_shifted_upper {A : Finset (Point 7)}
    (baseCenter : Point 7) (coord : Point 7 ≃ₗᵢ[ℝ] Point 7)
    (z r : Fin 3 → ℝ) (hz : Function.Injective z) (hr : ∀ i, 0 < r i)
    (hm : ∃ i, (1 : ℝ) / 2 < r i)
    (hA : ∀ q ∈ A, ∃ i : Fin 3, InAxisPlane i (coord.symm (q - baseCenter)) ∧
      coord.symm (q - baseCenter) (axisIndex 3) = z i ∧
      ‖coord.symm (q - baseCenter)‖ ^ 2 = r i + (z i) ^ 2)
    (hne : ∀ i : Fin 3, ∃ q ∈ A, coord.symm (q - baseCenter) (axisIndex 3) = z i)
    (hd : IsDiameterOne A) : diameterPairCount A ≤ sevenValue A.card := by
  classical
  let S (i : Fin 3) := A.filter (fun q => coord.symm (q - baseCenter) (axisIndex 3) = z i)
  have pos (i : Fin 3) : (S i).Nonempty := by
    obtain ⟨q, hq, eq⟩ := hne i
    exact ⟨q, mem_filter.mpr ⟨hq, eq⟩⟩
  have disj {i j : Fin 3} (hij : i ≠ j) : Disjoint (S i) (S j) := by
    refine disjoint_left.mpr fun q hi hj => ?_
    exact hij (hz ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2))
  have part : A = S 0 ∪ S 1 ∪ S 2 := by
    ext q
    simp only [mem_union]
    constructor
    · intro hq
      obtain ⟨i, _, eq, _⟩ := hA q hq
      have h : q ∈ S i := mem_filter.mpr ⟨hq, eq⟩
      fin_cases i
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    · rintro ((h | h) | h) <;> exact (mem_filter.mp h).1
  have on_circle (i : Fin 3) :
      ∃ (c : Point 7) (P : AffineSubspace ℝ (Point 7)),
        LocalCircle.IsOnCircle (S i) c (Real.sqrt (r i)) P := by
    apply axis_circle (S i) baseCenter coord i (z i) (r i)
    intro q hq
    obtain ⟨ha, hei⟩ := mem_filter.mp hq
    obtain ⟨j, supp, hej, len⟩ := hA q ha
    have hji : j = i := hz (hej.symm.trans hei)
    subst j
    exact ⟨supp, hej, len⟩
  obtain ⟨c₀, P₀, h₀⟩ := on_circle 0
  obtain ⟨c₁, P₁, h₁⟩ := on_circle 1
  obtain ⟨c₂, P₂, h₂⟩ := on_circle 2
  apply seven_circle_upper part (disj (by decide)) (disj (by decide)) (disj (by decide))
    (pos 0) (pos 1) (pos 2) h₀ h₁ h₂ _ (isDiameterOne_iff.mp hd).1
  obtain ⟨i, hi⟩ := hm
  have hbig : 1 / 2 < Real.sqrt (r i) ^ 2 := by
    rwa [Real.sq_sqrt (hr i).le]
  fin_cases i
  · exact Or.inl hbig
  · exact Or.inr (Or.inl hbig)
  · exact Or.inr (Or.inr hbig)

end Erdos223
