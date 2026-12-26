import ErdosProblems.Erdos223.CarrierFiveUpper

/-!
# Unit pairs on the two spheres of a weak five-dimensional carrier

At a shared point we count the two incident blocks with that point in both.
Otherwise the two blocks are disjoint and points away from a core circle
have at most two neighbours on it.
-/

namespace Erdos223.FiveWeakCarrier.Carrier

open FiveWeakOptimization

noncomputable section

variable (C : Carrier)

private lemma radius_dichotomy :
    1 / Real.sqrt 2 ≤ C.firstSphereRadius ∨
    1 / Real.sqrt 2 ≤ C.secondSphereRadius := by
  have hs : (1 / Real.sqrt 2 : ℝ) ^ 2 = 1 / 2 := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  by_contra! h
  have h₁ := pow_lt_pow_left₀ h.1 C.firstSphereRadius_nonneg (by decide : 2 ≠ 0)
  have h₂ := pow_lt_pow_left₀ h.2 C.secondSphereRadius_nonneg (by decide : 2 ≠ 0)
  nlinarith [C.first_cross_radius_sq, C.secondSphereRadius_sq,
    sq_nonneg (dist C.firstCenter C.secondCenter)]

private lemma upper_of_data {n edges k₁ k₂ : ℕ}
    (hn : 18 ≤ n) (D : WeakFiveData n edges k₁ k₂) :
    edges ≤ turanNumber 2 n + n := by
  rcases le_total edges (turanNumber 2 n + n) with h | h
  · exact h
  · exact (weak_five_upper hn D h).2.le

private lemma sphere_only_upper {n e : ℕ} (hn : 18 ≤ n) (he : e + 2 ≤ 2 * n) :
    e ≤ turanNumber 2 n + n := by
  have h := mul_le_turanNumber_two (show (n - 1) + 1 = n by omega)
  omega

private lemma restrict_dist {A B : Finset (Point 5)} (h : B ⊆ A)
    (hd : ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ 1) :
    ∀ x ∈ B, ∀ y ∈ B, dist x y ≤ 1 :=
  fun x hx y hy => hd x (h hx) y (h hy)

private lemma split_spheres {A : Finset (Point 5)}
    (hA : ∀ x ∈ A, x ∈ C.firstSphere ∨ x ∈ C.secondSphere) :
    ∃ S T : Finset (Point 5), S ∪ T = A ∧ Disjoint S T ∧
      (∀ x ∈ S, x ∈ C.firstSphere) ∧ (∀ x ∈ T, x ∈ C.secondSphere) := by
  classical
  let S := A.filter (· ∈ C.firstSphere)
  have hsub : S ⊆ A := Finset.filter_subset _ _
  refine ⟨S, A \ S, Finset.union_sdiff_of_subset hsub, ?_, ?_, ?_⟩
  · exact Finset.disjoint_left.mpr (fun _ hx hy => (Finset.mem_sdiff.mp hy).2 hx)
  · exact fun x hx => (Finset.mem_filter.mp hx).2
  · intro x hx
    obtain ⟨ha, hs⟩ := Finset.mem_sdiff.mp hx
    exact (hA x ha).resolve_left (fun h => hs (Finset.mem_filter.mpr ⟨ha, h⟩))

private lemma common_count (X S T : Finset (Point 5))
    (hX : Disjoint X (S ∪ T)) (hST : Disjoint S T) :
    diameterPairCount (X ∪ (S ∪ T)) ≤
      S.card * T.card + diameterPairCount (X ∪ S) + diameterPairCount (X ∪ T) := by
  have hXS := hX.mono_right (Finset.subset_union_left (s₁ := S) (s₂ := T))
  have hXT := hX.mono_right (Finset.subset_union_right (s₁ := S) (s₂ := T))
  have hxu : X.product (S ∪ T) = X.product S ∪ X.product T := Finset.product_union
  rw [diameterPairCount_union_of_disjoint X (S ∪ T) hX,
    diameterPairCount_union_of_disjoint S T hST,
    diameterPairCount_union_of_disjoint X S hXS,
    diameterPairCount_union_of_disjoint X T hXT,
    hxu, Finset.filter_union]
  let p := fun e : Point 5 × Point 5 => dist e.1 e.2 = 1
  have h := Finset.card_union_le ((X.product S).filter p) ((X.product T).filter p)
  have h' := Finset.card_filter_le (S.product T) p
  rw [show (S.product T).card = S.card * T.card from Finset.card_product S T] at h'
  unfold p at h h'
  omega

private lemma circle_split_bounds {S K : Finset (Point 5)} {c : Point 5} {r R : ℝ}
    {P : AffineSubspace ℝ (Point 5)}
    (hK : K ⊆ S)
    (hcircle : LocalCircle.IsOnCircle (S \ K) c r P)
    (hcross : ((K.product (S \ K)).filter fun e => dist e.1 e.2 = 1).card ≤ 2 * K.card)
    (hcoarse : K.Nonempty → diameterPairCount K + 2 ≤ 2 * K.card)
    (hlarge : 1 / Real.sqrt 2 ≤ R → diameterPairCount K ≤ K.card)
    (hdist : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ 1) :
    (0 < K.card → diameterPairCount S + 2 ≤ S.card + 3 * K.card) ∧
    (1 / Real.sqrt 2 ≤ R → 1 / Real.sqrt 3 < r →
      diameterPairCount S ≤ 1 + 3 * K.card) ∧
    (S.card < diameterPairCount S → 0 < K.card) := by
  have hu : K ∪ (S \ K) = S := Finset.union_sdiff_of_subset hK
  have hd : Disjoint K (S \ K) := Finset.disjoint_left.mpr (fun _ hx hy => (Finset.mem_sdiff.mp hy).2 hx)
  have he := diameterPairCount_union_of_disjoint K (S \ K) hd
  have hm := Finset.card_union_of_disjoint hd
  rw [hu] at he hm
  have hc := LocalCircle.diameterPairCount_le_card hcircle
  refine ⟨?_, ?_, ?_⟩
  · intro hk
    have := hcoarse (Finset.card_pos.mp hk)
    omega
  · intro hR hr
    have := hlarge hR
    have h₁ := LocalSphere.diameterPairCount_circle_le_one_of_radius_gt_of_dist_le
      hcircle hr (restrict_dist Finset.sdiff_subset hdist)
    omega
  · intro hex
    by_contra! h
    have hk : K = ∅ := Finset.card_eq_zero.mp (by omega)
    rw [hk, Finset.sdiff_empty] at hc
    omega


/-- Counting the shared point on each sphere only requires choosing one such
point. Any other overlap can be assigned to either block. -/
private lemma common_upper {A : Finset (Point 5)} (hn : 18 ≤ A.card)
    (hA : ∀ x ∈ A, x ∈ C.firstSphere ∨ x ∈ C.secondSphere)
    (hdist : ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ 1)
    {z : Point 5} (hz : z ∈ A) (hz₁ : z ∈ C.firstSphere) (hz₂ : z ∈ C.secondSphere) :
    diameterPairCount A ≤ turanNumber 2 A.card + A.card := by
  obtain ⟨S, T, hST, hd, hs, ht⟩ := C.split_spheres (A := A.erase z)
    (fun x hx => hA x (Finset.mem_erase.mp hx).2)
  let X : Finset (Point 5) := {z}
  have hX : Disjoint X (S ∪ T) := by rw [hST]; simp [X]
  have hu : X ∪ (S ∪ T) = A := by rw [hST]; simp [X, hz]
  have hXS : X ∪ S ⊆ A := by
    rw [← hu]
    exact Finset.union_subset_union (Finset.Subset.refl X) Finset.subset_union_left
  have hXT : X ∪ T ⊆ A := by
    rw [← hu]
    exact Finset.union_subset_union (Finset.Subset.refl X) Finset.subset_union_right
  have hs' : ∀ x ∈ X ∪ S, x ∈ C.firstSphere := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact (Finset.mem_singleton.mp hx).symm ▸ hz₁
    · exact hs x hx
  have ht' : ∀ x ∈ X ∪ T, x ∈ C.secondSphere := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact (Finset.mem_singleton.mp hx).symm ▸ hz₂
    · exact ht x hx
  have hsne : (X ∪ S).Nonempty := ⟨z, Finset.mem_union_left _ (by simp [X])⟩
  have htne : (X ∪ T).Nonempty := ⟨z, Finset.mem_union_left _ (by simp [X])⟩
  have hds := restrict_dist hXS hdist
  have hdt := restrict_dist hXT hdist
  have h₁ : (X ∪ S).card = 1 + S.card := by
    rw [Finset.card_union_of_disjoint (hX.mono_right Finset.subset_union_left)]
    simp [X]
  have h₂ : (X ∪ T).card = 1 + T.card := by
    rw [Finset.card_union_of_disjoint (hX.mono_right Finset.subset_union_right)]
    simp [X]
  have hsum : S.card + T.card + 1 = A.card := by
    rw [← hu, Finset.card_union_of_disjoint hX, Finset.card_union_of_disjoint hd]
    simp [X, add_comm]
  have he := common_count X S T hX hd
  rw [hu] at he
  refine upper_of_data (k₁ := 0) (k₂ := 0) hn (.commonPole
    ⟨S.card, T.card, diameterPairCount (X ∪ S), diameterPairCount (X ∪ T),
      hsum, ?_, ?_, ?_, ?_⟩)
  · simpa using he
  · have := C.firstSphere_add_two_le hs' hsne hds
    omega
  · have := C.secondSphere_add_two_le ht' htne hdt
    omega
  · rcases C.radius_dichotomy with hr | hr
    · have := LocalSphere.fiveWeakCarrier_firstSphere_le_card C hs' hr hds
      omega
    · have := LocalSphere.fiveWeakCarrier_secondSphere_le_card C ht' hr hdt
      omega


private lemma disjoint_upper {A : Finset (Point 5)} (hn : 18 ≤ A.card)
    (hA : ∀ x ∈ A, x ∈ C.firstSphere ∨ x ∈ C.secondSphere)
    (hdist : ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ 1)
    (hno : ¬ ∃ z ∈ A, z ∈ C.firstSphere ∧ z ∈ C.secondSphere) :
    diameterPairCount A ≤ turanNumber 2 A.card + A.card := by
  obtain ⟨S, T, hu, hd, hs, ht⟩ := C.split_spheres hA
  have hSA : S ⊆ A := hu ▸ Finset.subset_union_left
  have hTA : T ⊆ A := hu ▸ Finset.subset_union_right
  have hds := restrict_dist hSA hdist
  have hdt := restrict_dist hTA hdist
  have hne : A.Nonempty := Finset.card_pos.mp (by omega)
  by_cases hS : S.Nonempty
  case neg =>
    have h : T = A := by simpa [Finset.not_nonempty_iff_eq_empty.mp hS] using hu
    rw [h] at ht
    exact sphere_only_upper hn (C.secondSphere_add_two_le ht hne hdist)
  by_cases hT : T.Nonempty
  case neg =>
    have h : S = A := by simpa [Finset.not_nonempty_iff_eq_empty.mp hT] using hu
    rw [h] at hs
    exact sphere_only_upper hn (C.firstSphere_add_two_le hs hne hdist)
  let K := C.firstOffCircle S
  let L := C.secondOffCircle T
  have hK : K ⊆ S := fun _ hx => (C.mem_firstOffCircle.mp hx).1
  have hL : L ⊆ T := fun _ hx => (C.mem_secondOffCircle.mp hx).1
  have hsc : ∀ x ∈ S \ K, x ∈ C.firstCircle := by
    intro x hx
    obtain ⟨hxS, hxK⟩ := Finset.mem_sdiff.mp hx
    by_contra h
    exact hxK (C.mem_firstOffCircle.mpr ⟨hxS, h⟩)
  have htc : ∀ x ∈ T \ L, x ∈ C.secondCircle := by
    intro x hx
    obtain ⟨hxT, hxL⟩ := Finset.mem_sdiff.mp hx
    by_contra h
    exact hxL (C.mem_secondOffCircle.mpr ⟨hxT, h⟩)
  have hK' : ∀ x ∈ K, x ∈ C.firstSphere := fun x hx => hs x (hK hx)
  have hL' : ∀ x ∈ L, x ∈ C.secondSphere := fun x hx => ht x (hL hx)
  have hdk := restrict_dist hK hds
  have hdl := restrict_dist hL hdt
  have hcK := C.crossDiameterCount_exception_firstCircle_le K (S \ K) hsc
    (fun x hx hh => hno ⟨x, hSA (hK hx), hK' x hx, hh⟩)
  have hcL := C.crossDiameterCount_exception_secondCircle_le L (T \ L) htc
    (fun x hx hh => hno ⟨x, hTA (hL hx), hh, hL' x hx⟩)
  obtain ⟨hfs, hls, hps⟩ := circle_split_bounds
    (c := C.firstCenter) (r := C.firstRadius) (P := C.firstPlane)
    (R := C.firstSphereRadius) hK ⟨C.first_finrank, C.firstCenter_mem, hsc⟩ hcK
    (fun hk => C.firstSphere_add_two_le hK' hk hdk)
    (fun hr => LocalSphere.fiveWeakCarrier_firstSphere_le_card C hK' hr hdk) hds
  obtain ⟨hft, hlt, hpt⟩ := circle_split_bounds
    (c := C.secondCenter) (r := C.secondRadius) (P := C.secondPlane)
    (R := C.secondSphereRadius) hL ⟨C.second_finrank, C.secondCenter_mem, htc⟩ hcL
    (fun hl => C.secondSphere_add_two_le hL' hl hdl)
    (fun hr => LocalSphere.fiveWeakCarrier_secondSphere_le_card C hL' hr hdl) hdt
  have hsum : S.card + T.card = A.card := by
    rw [← hu, Finset.card_union_of_disjoint hd]
  have he := C.diameterPairCount_union_add_offProduct S T hd hs ht
  rw [hu] at he
  have hsmall₁ := fun hr => LocalSphere.fiveWeakCarrier_firstSphere_le_card C hs hr hds
  have hsmall₂ := fun hr => LocalSphere.fiveWeakCarrier_secondSphere_le_card C ht hr hdt
  refine upper_of_data (k₁ := K.card) (k₂ := L.card) hn (.disjoint
    ⟨S.card, T.card, diameterPairCount S, diameterPairCount T, hsum, ?_,
      C.firstSphere_add_two_le hs hS hds, C.secondSphere_add_two_le ht hT hdt,
      C.radius_dichotomy.imp hsmall₁ hsmall₂, hfs, hft, ?_, ?_, hps, hpt⟩)
  · rw [show K = C.firstOffCircle S from rfl, show L = C.secondOffCircle T from rfl,
      he, Nat.add_comm (diameterPairCount S)]
  · intro h
    have hr := mt hsmall₁ (not_le.mpr h)
    exact hlt (C.radius_dichotomy.resolve_left hr)
      (LocalSphere.invSqrtThree_lt_of_sq_add_sq_eq_one_of_lt_invSqrtTwo
        C.firstSphereRadius_nonneg C.secondRadius_nonneg C.first_cross_radius_sq
        (lt_of_not_ge hr))
  · intro h
    have hr := mt hsmall₂ (not_le.mpr h)
    exact hls (C.radius_dichotomy.resolve_right hr)
      (LocalSphere.invSqrtThree_lt_of_sq_add_sq_eq_one_of_lt_invSqrtTwo
        C.secondSphereRadius_nonneg C.firstRadius_nonneg
        ((add_comm _ _).trans C.second_cross_radius_sq) (lt_of_not_ge hr))

/-- The sharp upper bound on any diameter-at-most-one subset of a weak
five-dimensional carrier. No assumptions on the two block sizes, their
overlap, or the relative positions of the circle centres are needed. -/
theorem weak_upper {A : Finset (Point 5)} (hn : 18 ≤ A.card)
    (hA : ∀ x ∈ A, x ∈ C.firstSphere ∨ x ∈ C.secondSphere)
    (hdist : ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ 1) :
    diameterPairCount A ≤ turanNumber 2 A.card + A.card := by
  by_cases h : ∃ z ∈ A, z ∈ C.firstSphere ∧ z ∈ C.secondSphere
  · obtain ⟨z, hz, hz₁, hz₂⟩ := h
    exact C.common_upper hn hA hdist hz hz₁ hz₂
  · exact C.disjoint_upper hn hA hdist h

end

end Erdos223.FiveWeakCarrier.Carrier
