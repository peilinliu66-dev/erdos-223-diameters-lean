import ErdosProblems.Erdos223.CarrierOddReplacement
import ErdosProblems.Erdos223.LocalSphere

namespace Erdos223.CarrierOdd

open Finset AssignmentIntegration
noncomputable section

variable {d p : ℕ}

/-- Each component lies in the image of its two coordinate directions and
the common axis. This gives a three-dimensional linear space through the
carrier center even when the finite subset itself spans a smaller space. -/
private lemma sphere_space (K : Carrier d p) (i : Fin p) :
    ∃ U : Submodule ℝ (Point d), Module.finrank ℝ U = 3 ∧
      ∀ x ∈ K.sphere i, x - K.center ∈ U := by
  let u := planeFirst p i
  let v := planeSecond p i
  let w := axisIndex p
  have huv : u ≠ v := planeFirst_ne_planeSecond p i i
  have huw : u ≠ w := planeFirst_ne_axisIndex p i
  have hvw : v ≠ w := planeSecond_ne_axisIndex p i
  let e : Fin 3 → Fin (2 * p + 1) := ![u, v, w]
  have inj : Function.Injective e := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [e]
  let B := EuclideanSpace.basisFun (Fin (2 * p + 1)) ℝ
  let V : Fin 3 → Point d := (B.map K.coord) ∘ e
  let U := Submodule.span ℝ (Set.range V)
  have li : LinearIndependent ℝ V :=
    (B.map K.coord).orthonormal.linearIndependent.comp e inj
  have mem (j : Fin 3) : K.coord (B (e j)) ∈ U :=
    Submodule.subset_span (s := Set.range V) ⟨j, by simp [V]⟩
  refine ⟨U, by simpa only [Fintype.card_fin] using finrank_span_eq_card li, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have expand : x = x u • B u + x v • B v + x w • B w := by
    ext j
    by_cases hju : j = u
    · subst j
      simp [B, huv, huw]
    by_cases hjv : j = v
    · subst j
      simp [B, hju, hvw]
    by_cases hjw : j = w
    · subst j
      simp [B, hju, hjv]
    have hz := hx.1 j hju hjv hjw
    simp [B, hju, hjv, hjw, hz]
  have he := congrArg K.coord expand
  rw [map_add, map_add, map_smul, map_smul, map_smul] at he
  rw [Carrier.place, add_sub_cancel_left, he]
  exact U.add_mem (U.add_mem (U.smul_mem (x u) (mem 0)) (U.smul_mem (x v) (mem 1)))
    (U.smul_mem (x w) (mem 2))

private lemma sphere_local (K : Carrier d p) (i : Fin p) (B : Finset (Point d))
    (subset : ∀ x ∈ B, x ∈ K.sphere i)
    (bound : ∀ x ∈ B, ∀ y ∈ B, dist x y ≤ 1) :
    diameterPairCount B ≤ B.card := by
  obtain ⟨U, hrank, hU⟩ := sphere_space K i
  refine LocalSphere.diameterPairCount_le_card_of_mem_sphere_in_finrank_three_of_dist_le
    (c := K.center) (r := 1 / Real.sqrt 2) U hrank
    (fun x hx => hU x (subset x hx)) ?_ le_rfl bound
  intro x hx
  obtain ⟨y, hy, rfl⟩ := subset x hx
  rw [dist_eq_norm, Carrier.place, add_sub_cancel_left, K.coord.norm_map]
  exact hy.2

namespace Assignment

variable {A : Finset (Point d)} (Q : Assignment (p := p) A)

lemma partPoints_mem {i : Fin p} {x : Point d} (hx : x ∈ Q.partPoints i) :
    ∃ hxA : x ∈ A, Q.part ⟨x, hxA⟩ = i := by
  obtain ⟨a, ha, rfl⟩ := mem_map.mp hx
  exact ⟨a.2, (mem_partFinset_iff Q).mp ha⟩

private lemma part_sphere (i : Fin p) : ∀ x ∈ Q.partPoints i, x ∈ Q.carrier.sphere i := by
  intro x hx
  obtain ⟨hA, rfl⟩ := Q.partPoints_mem hx
  exact Q.mem_sphere ⟨x, hA⟩

private lemma part_dist (diam : IsDiameterOne A) (i : Fin p) :
    ∀ x ∈ Q.partPoints i, ∀ y ∈ Q.partPoints i, dist x y ≤ 1 :=
  fun x hx y hy => (isDiameterOne_iff.mp diam).1 x (Q.partPoints_mem hx).choose y
    (Q.partPoints_mem hy).choose

lemma local_bound (diam : IsDiameterOne A) (i : Fin p) :
    Q.localInsideCount i ≤ partCard Q i := by
  simpa only [localInsideCount, Q.card_partPoints] using
    sphere_local Q.carrier i (Q.partPoints i) (Q.part_sphere i) (Q.part_dist diam i)

/-- Every equatorial point gives one extra edge to an available pole. -/
private lemma cross_pole (i : Fin p) (z : Point d)
    (eqdist : ∀ x ∈ Q.carrier.equator i, dist z x = 1) :
    partCard Q i ≤
      ((({z} : Finset (Point d)).product (Q.partPoints i)).filter
        fun a => dist a.1 a.2 = 1).card + Q.offCount i := by
  classical
  let E := (partFinset Q i).filter fun x => x.1 ∈ Q.carrier.equator i
  have hE : E.card + Q.offCount i = partCard Q i := by
    have h := card_filter_add_card_filter_not (s := partFinset Q i)
      (fun x => x.1 ∈ Q.carrier.equator i)
    simpa only [E, partCard, offCount, offPoints, partFinset, filter_filter] using h
  rw [← hE]
  apply Nat.add_le_add_right
  apply card_le_card_of_injOn (fun x => (z, x.val))
  · intro x hx
    obtain ⟨hpart, heq⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_singleton_self _, mem_map.mpr ⟨x, hpart, rfl⟩⟩, eqdist x.1 heq⟩
  · intro x _ y _ h
    exact Subtype.ext (congrArg Prod.snd h)

/-- Use a pole for one local estimate only. It need not belong to the
original set. All new pole-equator edges count against the sphere bound. -/
private lemma local_with_pole (diam : IsDiameterOne A) (i : Fin p) (z : Point d)
    (sphere : z ∈ Q.carrier.sphere i) (fresh : z ∉ Q.partPoints i)
    (safe : ∀ x ∈ Q.partPoints i, dist z x ≤ 1)
    (eqdist : ∀ x ∈ Q.carrier.equator i, dist z x = 1) :
    Q.localInsideCount i ≤ 1 + Q.offCount i := by
  classical
  let B := ({z} : Finset (Point d)) ∪ Q.partPoints i
  have dis : Disjoint ({z} : Finset (Point d)) (Q.partPoints i) := by
    simpa only [disjoint_singleton_left] using fresh
  have mem : ∀ x ∈ B, x ∈ Q.carrier.sphere i := by
    intro x hx
    rcases mem_union.mp hx with hx | hx
    · rwa [mem_singleton.mp hx]
    · exact Q.part_sphere i x hx
  have bd : ∀ x ∈ B, ∀ y ∈ B, dist x y ≤ 1 := by
    intro x hx y hy
    rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
    · simp [mem_singleton.mp hx, mem_singleton.mp hy]
    · rw [mem_singleton.mp hx]
      exact safe y hy
    · rw [mem_singleton.mp hy, dist_comm]
      exact safe x hx
    · exact Q.part_dist diam i x hx y hy
  have h := sphere_local Q.carrier i B mem bd
  have hx := Q.cross_pole i z eqdist
  dsimp only [B] at h
  rw [diameterPairCount_union_of_disjoint _ _ dis, card_union_of_disjoint dis,
    card_singleton, Q.card_partPoints] at h
  unfold localInsideCount
  omega

private lemma pole_on (s : PoleSign) (i : Fin p) :
    Q.carrier.place (s.pole p) ∈ Q.carrier.sphere i := by
  refine ⟨s.pole p, ?_, rfl⟩
  cases s
  · exact positivePole_onSphere i
  · exact negativePole_onSphere i

private lemma pole_not_eq (s : PoleSign) (i : Fin p) :
    Q.carrier.place (s.pole p) ∉ Q.carrier.equator i := by
  rintro ⟨x, hx, he⟩
  have : x = s.pole p := Q.carrier.place_injective he
  subst x
  cases s
  · exact positivePole_not_onEquator i hx
  · exact negativePole_not_onEquator i hx

/-- Choose a distinguished part and a pole safe for all the other parts.
An existing pole is preferred and its assigned part becomes distinguished.
If both poles are absent, the sign follows from any active part. -/
private lemma choose_pole (hp : 0 < p) (diam : IsDiameterOne A) :
    ∃ (r : Fin p) (z : Point d),
      (0 < Q.offCount r ∨ ∀ i, Q.offCount i = 0) ∧
      (∀ i, z ∈ Q.carrier.sphere i) ∧ z ∉ Q.outsidePoints r ∧
      ∀ x : {x : Point d // x ∈ A}, Q.part x ≠ r → dist z x.1 ≤ 1 := by
  have bd := (isDiameterOne_iff.mp diam).1
  by_cases poles : ∃ s : PoleSign, Q.carrier.place (s.pole p) ∈ A
  · obtain ⟨s, hs⟩ := poles
    let a : {x : Point d // x ∈ A} := ⟨Q.carrier.place (s.pole p), hs⟩
    refine ⟨Q.part a, a.1, Or.inl ?_, Q.pole_on s, ?_, fun x _ => bd _ a.2 _ x.2⟩
    · exact card_pos.mpr ⟨a, Q.mem_offPoints_iff.mpr ⟨rfl, Q.pole_not_eq s _⟩⟩
    · intro ha
      obtain ⟨_, h⟩ := (Q.mem_outsidePoints_iff _).mp ha
      exact h rfl
  have fresh (s : PoleSign) (r : Fin p) :
      Q.carrier.place (s.pole p) ∉ Q.outsidePoints r :=
    fun h => poles ⟨s, ((Q.mem_outsidePoints_iff r).mp h).choose⟩
  by_cases active : ∃ r : Fin p, 0 < Q.offCount r
  · obtain ⟨r, hr⟩ := active
    obtain ⟨s, hs⟩ := Q.exists_safePoleSign_outside bd r hr
    exact ⟨r, _, Or.inl hr, Q.pole_on s, fresh s r, hs⟩
  have zero (i : Fin p) : Q.offCount i = 0 :=
    Nat.eq_zero_of_not_pos fun h => active ⟨i, h⟩
  let r : Fin p := ⟨0, hp⟩
  refine ⟨r, _, Or.inr zero, Q.pole_on .positive, fresh .positive r, ?_⟩
  intro x hxr
  rw [dist_comm]
  exact (Q.carrier.dist_eq_one_of_mem_equator_mem_sphere hxr
    (Q.mem_equator_of_offCount_eq_zero _ (zero _) x rfl) (Q.pole_on .positive r)).le

/-- The off-equator contribution in every other component is paid for by
the missing cross edges to one distinguished component. -/
lemma local_bounds_away (hp : 0 < p) (diam : IsDiameterOne A) :
    ∃ r : Fin p, ∀ i : Fin p, i ≠ r →
      Q.localInsideCount i ≤ 1 + Q.offCount r * Q.offCount i := by
  obtain ⟨r, z, active, sphere, fresh, safe⟩ := Q.choose_pole hp diam
  refine ⟨r, fun i hir => ?_⟩
  have outside (x : Point d) (hx : x ∈ Q.partPoints i) : x ∈ Q.outsidePoints r := by
    obtain ⟨ha, he⟩ := Q.partPoints_mem hx
    exact (Q.mem_outsidePoints_iff r).mpr ⟨ha, he ▸ hir⟩
  have safe' (x : Point d) (hx : x ∈ Q.partPoints i) : dist z x ≤ 1 := by
    obtain ⟨h, hxr⟩ := (Q.mem_outsidePoints_iff r).mp (outside x hx)
    exact safe ⟨x, h⟩ hxr
  have eqdist (x : Point d) (hx : x ∈ Q.carrier.equator i) : dist z x = 1 := by
    rw [dist_comm]
    exact Q.carrier.dist_eq_one_of_mem_equator_mem_sphere hir hx (sphere r)
  apply (Q.local_with_pole diam i z (sphere i) (fun h => fresh (outside z h))
    safe' eqdist).trans
  apply Nat.add_le_add_left
  rcases active with hr | zero
  · exact Nat.le_mul_of_pos_left _ hr
  · simp [zero]

end Assignment
end
end Erdos223.CarrierOdd
