import ErdosProblems.Erdos223.CarrierOddExactCore

/-!
# Three triples in dimension seven

The frame comes from the cross-unit triple theorem in CarrierOddExactCore.
The two remaining distance equations at a point determine its height
whenever their seed heights differ. A repeated seed height instead
determines a common centre for all the weak carrier spheres.
-/

open scoped RealInnerProductSpace

namespace Erdos223.CarrierOdd

noncomputable section

/-- An equal pair of heights produces a common centre. A point assigned
to either of those parts can still use the other part's equation. -/
private theorem seven_repeated_height (z r : Fin 3 → ℝ)
    (he : ∀ {i j : Fin 3}, i ≠ j → r i + r j + (z i - z j)^2 = 1)
    (hn : ¬ Function.Injective z) :
    ∃ s : ℝ, ∀ (i : Fin 3) (w R : ℝ),
      (∀ j, j ≠ i → R + r j + (w - z j)^2 = 1) →
      R + (w - s)^2 = (1 : ℝ)/2 := by
  unfold Function.Injective at hn
  push Not at hn
  obtain ⟨i, j, hz, hij⟩ := hn
  have hthird : ∀ i j : Fin 3, ∃ k, i ≠ k ∧ j ≠ k := by decide
  obtain ⟨k, hik, hjk⟩ := hthird i j
  have eij := he hij
  have eik := he hik
  have ejk := he hjk
  rw [hz] at eij eik
  have hi : r i = (1 : ℝ)/2 := by linarith only [eij, eik, ejk]
  have hj : r j = (1 : ℝ)/2 := by linarith only [eij, eik, ejk]
  refine ⟨z j, ?_⟩
  intro m w R hw
  by_cases hm : j = m
  · subst m
    have h := hw i hij
    rw [hz] at h
    linarith only [h, hi]
  · linarith only [hw j hm, hj]

/-- Subtraction eliminates the squared radial coordinate. -/
private theorem seven_unique_height (z r : Fin 3 → ℝ)
    (he : ∀ {i j : Fin 3}, i ≠ j → r i + r j + (z i - z j)^2 = 1)
    (hz : Function.Injective z) (i : Fin 3) (w R : ℝ)
    (hw : ∀ j, j ≠ i → R + r j + (w - z j)^2 = 1) :
    w = z i ∧ R = r i := by
  have hother : ∀ i : Fin 3, ∃ j k, j ≠ i ∧ k ≠ i ∧ j ≠ k := by decide
  obtain ⟨j, k, hji, hki, hjk⟩ := hother i
  have hprod : (w - z i) * (z j - z k) = 0 := by
    linarith only [he hji.symm, he hki.symm, hw j hji, hw k hki]
  have hwz := sub_eq_zero.mp
    ((mul_eq_zero.mp hprod).resolve_right (sub_ne_zero.mpr (hz.ne hjk)))
  refine ⟨hwz, ?_⟩
  subst w
  linarith only [he hji.symm, hw j hji]

private theorem seven_middle_radius (z r : Fin 3 → ℝ)
    (he : ∀ {i j : Fin 3}, i ≠ j → r i + r j + (z i - z j)^2 = 1)
    (hz : Function.Injective z) : ∃ i, (1 : ℝ)/2 < r i := by
  let e := Tuple.sort z
  have hm : StrictMono (z ∘ e) :=
    (Tuple.monotone_sort z).strictMono_of_injective (hz.comp e.injective)
  have h₁ : z (e 0) < z (e 1) := hm (by decide : (0 : Fin 3) < 1)
  have h₂ : z (e 1) < z (e 2) := hm (by decide : (1 : Fin 3) < 2)
  have h₀₁ := he (e.injective.ne (by decide : (0 : Fin 3) ≠ 1))
  have h₁₂ := he (e.injective.ne (by decide : (1 : Fin 3) ≠ 2))
  have h₀₂ := he (e.injective.ne (by decide : (0 : Fin 3) ≠ 2))
  exact ⟨e 1, by
    linarith only [h₀₁, h₁₂, h₀₂, mul_pos (sub_pos.mpr h₁) (sub_pos.mpr h₂)]⟩

/-- The radial square and axial square in the new centre's frame. -/
private lemma seven_norm_sub_axis (u : Point 7) (s : ℝ) :
    ‖u - axisVector 3 s‖ ^ 2 =
      (‖u‖ ^ 2 - u (axisIndex 3) ^ 2) + (u (axisIndex 3) - s) ^ 2 := by
  have hin : inner ℝ u (axisVector 3 s) = s * u (axisIndex 3) := by
    unfold axisVector
    rw [EuclideanSpace.inner_single_right]
    simp
  have hn : ‖axisVector 3 s‖ ^ 2 = s ^ 2 := by
    rw [axisVector, PiLp.norm_single, Real.norm_eq_abs, sq_abs]
  rw [norm_sub_sq_real, hin, hn]
  ring

private lemma seven_weak_of_centred_energy {A : Finset (Point 7)}
    (b : Point 7) (coord : Point 7 ≃ₗᵢ[ℝ] Point 7) (s : ℝ)
    (hA : ∀ q ∈ A, ∃ i : Fin 3,
      InAxisPlane i (coord.symm (q - b)) ∧
      ‖coord.symm (q - b) - axisVector 3 s‖ ^ 2 = (1 : ℝ)/2) :
    IsWeakCarrierSet (p := 3) A := by
  let c := b + coord (axisVector 3 s)
  have hmove (q : Point 7) :
      coord.symm (q - c) = coord.symm (q - b) - axisVector 3 s := by
    rw [show q - c = q - b - coord (axisVector 3 s) by dsimp [c]; abel,
      map_sub, coord.symm_apply_apply]
  let part := fun q : {q // q ∈ A} => (hA q.1 q.2).choose
  apply isWeakCarrierSet_of_coordinate_certificate_sq c coord part
  · intro q k hk₁ hk₂ hk₃
    have hu := (hA q.1 q.2).choose_spec.1 k hk₁ hk₂ hk₃
    rw [hmove, PiLp.sub_apply, hu, axisVector_apply, if_neg hk₃, sub_zero]
  · intro q
    rw [hmove]
    exact (hA q.1 q.2).choose_spec.2

/-- Two distinct points at the same height and the same radial square
cannot both lie on the axis. -/
private lemma seven_positive_radius (u : Fin 3 → Point 7) (hinj : Function.Injective u)
    (s r : ℝ)
    (h : ∀ a, u a (axisIndex 3) = s ∧
      ‖u a‖ ^ 2 - (u a (axisIndex 3)) ^ 2 = r) : 0 < r := by
  have hne : ∃ a, u a ≠ axisVector 3 s := by
    by_contra! haxis
    exact (hinj.ne (by decide : (0 : Fin 3) ≠ 1)) ((haxis 0).trans (haxis 1).symm)
  obtain ⟨a, ha⟩ := hne
  have hp := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr ha))
  rw [seven_norm_sub_axis, (h a).2, (h a).1] at hp
  simpa using hp

/-- A cover by completions of three cross-unit triples either fits one
weak carrier or lies on three shifted circles. In the latter case all
three radii are positive and the middle squared radius exceeds 1/2. -/
theorem seven_geometric_cases {A : Finset (Point 7)}
    (x : Fin 3 → Fin 3 → Point 7) (hs : ∀ i a, x i a ∈ A)
    (hi : ∀ i, Function.Injective (x i))
    (hc : ∀ {i j}, i ≠ j → ∀ a b, dist (x i a) (x j b) = 1)
    (cover : ∀ q ∈ A, ∃ i : Fin 3, ∀ j, j ≠ i → ∀ a, dist q (x j a) = 1) :
    IsWeakCarrierSet (p := 3) A ∨
      ∃ (b : Point 7) (coord : Point 7 ≃ₗᵢ[ℝ] Point 7) (z r : Fin 3 → ℝ),
        Function.Injective z ∧
        (∀ i, 0 < r i) ∧
        (∃ i, (1 : ℝ)/2 < r i) ∧
        (∀ {i j}, i ≠ j → r i + r j + (z i - z j)^2 = 1) ∧
        (∀ q ∈ A, ∃ i : Fin 3, InAxisPlane i (coord.symm (q - b)) ∧
          coord.symm (q - b) (axisIndex 3) = z i ∧
          ‖coord.symm (q - b)‖ ^ 2 = r i + (z i)^2) ∧
        (∀ i : Fin 3, ∃ q ∈ A, coord.symm (q - b) (axisIndex 3) = z i) := by
  obtain ⟨b, coord, hcoord⟩ :=
    exists_axisPlane_coordinates_of_cross_unit_triples (p := 3) (by decide) x hi hc
  let U := fun q : Point 7 => coord.symm (q - b)
  let H := fun q : Point 7 => U q (axisIndex 3)
  let R := fun q : Point 7 => ‖U q‖ ^ 2 - (H q)^2
  let z := fun i => H (x i 0)
  let r := fun i => R (x i 0)
  have hseed (i : Fin 3) (a : Fin 3) : ∀ j, j ≠ i → ∀ c, dist (x i a) (x j c) = 1 :=
    fun _ hj c => hc hj.symm a c
  have henergy (i : Fin 3) (q : Point 7)
      (h : ∀ j, j ≠ i → ∀ a, dist q (x j a) = 1) :
      ∀ j, j ≠ i → R q + r j + (H q - z j)^2 = 1 := by
    intro j hj
    exact axisPlane_energy_eq_of_dist_seed b coord hj.symm q (x j 0) (z j) (r j)
      (hcoord i q h) (hcoord j (x j 0) (hseed j 0)) rfl
      (sub_add_cancel (‖U (x j 0)‖ ^ 2) ((z j)^2)).symm (h j hj 0)
  have he : ∀ {i j}, i ≠ j → r i + r j + (z i - z j)^2 = 1 :=
    fun {i j} hij => henergy i (x i 0) (hseed i 0) j hij.symm
  by_cases hz : Function.Injective z
  · have huniq (i : Fin 3) (q : Point 7)
        (h : ∀ j, j ≠ i → ∀ a, dist q (x j a) = 1) :
        H q = z i ∧ R q = r i :=
      seven_unique_height z r he hz i (H q) (R q) (henergy i q h)
    have hr : ∀ i, 0 < r i := by
      intro i
      apply seven_positive_radius (fun a => U (x i a)) _ (z i)
      · intro a
        exact huniq i (x i a) (hseed i a)
      · intro a c hac
        exact hi i (sub_left_inj.mp (coord.symm.injective hac))
    refine Or.inr ⟨b, coord, z, r, hz, hr, seven_middle_radius z r he hz, he, ?_, ?_⟩
    · intro q hq
      obtain ⟨i, h⟩ := cover q hq
      obtain ⟨h₁, h₂⟩ := huniq i q h
      refine ⟨i, hcoord i q h, h₁, ?_⟩
      change ‖U q‖ ^ 2 = r i + (z i)^2
      rw [← h₁, ← h₂]
      exact (sub_add_cancel _ _).symm
    · exact fun i => ⟨x i 0, hs i 0, rfl⟩
  · obtain ⟨s, hcenter⟩ := seven_repeated_height z r he hz
    left
    apply seven_weak_of_centred_energy b coord s
    intro q hq
    obtain ⟨i, h⟩ := cover q hq
    refine ⟨i, hcoord i q h, ?_⟩
    rw [seven_norm_sub_axis]
    exact hcenter i (H q) (R q) (henergy i q h)

end

end Erdos223.CarrierOdd
