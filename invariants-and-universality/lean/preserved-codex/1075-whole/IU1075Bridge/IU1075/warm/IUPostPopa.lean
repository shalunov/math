import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Group.Defs
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

open MeasureTheory MulAction
namespace IUPostPopa

variable {G Q Γ Ω X : Type*} [Group G] [Group Q]

abbrev N (F : Subgroup Q) := Subgroup.normalizer (F : Set Q)
abbrev D₀ (F : Subgroup Q) := N F ⧸ F.subgroupOf (N F)
abbrev P (π : G →* Q) (F : Subgroup Q) := (N F).comap π

def pr (π : G →* Q) (F : Subgroup Q) : P π F →* D₀ F :=
  (QuotientGroup.mk' (F.subgroupOf (N F))).comp (π.subgroupComap (N F))

def Above (π : G →* Q) (F : Subgroup Q) (g : G) (d : D₀ F) : Prop :=
  ∃ h : π g ∈ N F, QuotientGroup.mk' (F.subgroupOf (N F)) ⟨π g, h⟩ = d

section Lifts
variable [Countable G] (π : G →* Q) (F : Subgroup Q) (hπ : Function.Surjective π)

noncomputable def enumP : ℕ → P π F := (exists_surjective_nat (P π F)).choose

include hπ in
theorem occurs (d : D₀ F) : ∃ i, pr π F (enumP π F i) = d :=
  ((QuotientGroup.mk'_surjective (F.subgroupOf (N F))).comp
    ((π.subgroupComap_surjective (N F) hπ).comp
      (exists_surjective_nat (P π F)).choose_spec)) d

open scoped Classical in
noncomputable def lift (d : D₀ F) : G :=
  (enumP π F (Nat.find (occurs π F hπ d))).val

theorem lift_spec (d : D₀ F) : Above π F (lift π F hπ d) d := by
  classical
  exact ⟨(enumP π F (Nat.find (occurs π F hπ d))).property, Nat.find_spec (occurs π F hπ d)⟩

/-- Minimality for the coset of any representative, even if the enumeration repeats. -/
theorem lift_first (q : N F) :
    let d := QuotientGroup.mk' (F.subgroupOf (N F)) q
    let hit := fun i => ∃ z ∈ F.subgroupOf (N F), π.subgroupComap (N F) (enumP π F i) * z = q
    ∃ i, lift π F hπ d = (enumP π F i).val ∧ hit i ∧ ∀ j, hit j → i ≤ j := by
  classical
  intro d hit
  have test (i : ℕ) : pr π F (enumP π F i) = d ↔ hit i :=
    QuotientGroup.mk'_eq_mk' (F.subgroupOf (N F))
  have h := occurs π F hπ d
  exact ⟨Nat.find h, rfl, (test _).mp (Nat.find_spec h),
    fun j hj => Nat.find_min' h ((test j).mpr hj)⟩

theorem measurable_lift [Countable Q] [MeasurableSpace Ω] {t : Ω → D₀ F}
    (ht : Measurable[inferInstance, ⊤] t) :
    Measurable[inferInstance, ⊤] (fun u => lift π F hπ (t u)) := by
  classical
  let _ : MeasurableSpace (D₀ F) := ⊤
  have : Countable (D₀ F) := (QuotientGroup.mk'_surjective (F.subgroupOf (N F))).countable
  exact Measurable.find (f := fun i (_ : Ω) => (enumP π F i).val)
    (p := fun i u => pr π F (enumP π F i) = t u)
    (fun _ => measurable_const) (fun _ => measurableSet_eq_fun measurable_const ht)
    (fun u => occurs π F hπ (t u))
end Lifts

section Adjustment
variable [MulAction G X] {π : G →* Q} {F : Subgroup Q} {x y : X}

theorem adjusted_stabilizer {a : G} (ha : π a ∈ N F)
    (hx : (stabilizer G x).map π = F) :
    (stabilizer G (a⁻¹ • x)).map π = F := by
  have comm : π.comp (MulAut.conj a⁻¹).toMonoidHom =
      (MulAut.conj (π a)⁻¹).toMonoidHom.comp π := by
    ext z
    change π (a⁻¹ * z * (a⁻¹)⁻¹) = (π a)⁻¹ * π z * ((π a)⁻¹)⁻¹
    simp only [map_mul, map_inv]
  rw [stabilizer_smul_eq_stabilizer_map_conj, Subgroup.map_map, comm,
    ← Subgroup.map_map, hx]
  exact Subgroup.mem_normalizer_iff_map_conj_eq.mp ((N F).inv_mem ha)

theorem adjust_mover {a b g : G} {d e c r : D₀ F}
    (ha : Above π F a d) (hb : Above π F b e) (hg : g • x = y)
    (hc : Above π F g c) (ht : c = e * r * d⁻¹) :
    (b⁻¹ * g * a) • (a⁻¹ • x) = b⁻¹ • y ∧ Above π F (b⁻¹ * g * a) r := by
  refine ⟨by rw [mul_smul, smul_inv_smul, mul_smul, hg], ?_⟩
  obtain ⟨ua, va⟩ := ha
  obtain ⟨ub, vb⟩ := hb
  obtain ⟨ug, vg⟩ := hc
  let A : P π F := ⟨a, ua⟩
  let B : P π F := ⟨b, ub⟩
  let W : P π F := ⟨g, ug⟩
  change pr π F A = d at va
  change pr π F B = e at vb
  change pr π F W = c at vg
  refine ⟨(B⁻¹ * W * A).property, ?_⟩
  change pr π F (B⁻¹ * W * A) = r
  rw [map_mul, map_mul, map_inv, va, vb, vg, ht, mul_assoc e r,
    inv_mul_cancel_left, inv_mul_cancel_right]

theorem correct_mover {m : G} (hm : m • x = y) (hc : Above π F m 1)
    (hx : (stabilizer G x).map π = F) :
    π m ∈ F ∧ ∃ h ∈ stabilizer G x, π h = π m ∧
      m * h⁻¹ ∈ π.ker ∧ (m * h⁻¹) • x = y := by
  obtain ⟨hn, he⟩ := hc
  have hp : π m ∈ F :=
    (QuotientGroup.eq_one_iff (N := F.subgroupOf (N F)) ⟨π m, hn⟩).mp he
  refine ⟨hp, ?_⟩
  rw [← hx] at hp
  obtain ⟨h, hh, ph⟩ := Subgroup.mem_map.mp hp
  refine ⟨h, hh, ph, MonoidHom.mem_ker.mpr ?_, ?_⟩
  · rw [map_mul, map_inv, ph, mul_inv_cancel]
  · rw [mul_smul, mem_stabilizer_iff.mp ((stabilizer G x).inv_mem hh), hm]
end Adjustment

variable [MeasurableSpace Ω] [MeasurableSpace X] [MulAction G X]

theorem extend_lift {S : Set Ω} (hS : MeasurableSet S) {s : S → G}
    (hs : Measurable[inferInstance, ⊤] s) :
    ∃ w : Ω → G, Measurable[inferInstance, ⊤] w ∧
      (∀ u : S, w u = s u) ∧ ∀ u ∉ S, w u = 1 := by
  let _ : MeasurableSpace G := ⊤
  refine ⟨Function.extend Subtype.val s (fun _ => 1),
    (MeasurableEmbedding.subtype_coe hS).measurable_extend hs measurable_const,
    Subtype.val_injective.extend_apply _ _, ?_⟩
  intro u hu
  apply Function.extend_apply'
  rintro ⟨v, rfl⟩
  exact hu v.property

theorem measurable_adjustment [Countable G] [MeasurableConstSMul G X]
    {s : Ω → G} (hs : Measurable[inferInstance, ⊤] s)
    {f : Ω → X} (hf : Measurable f) : Measurable fun u => (s u)⁻¹ • f u := by
  let _ : MeasurableSpace G := ⊤
  have h : Measurable (fun z : G × Ω => z.1⁻¹ • f z.2) :=
    measurable_from_prod_countable_right fun g => hf.const_smul g⁻¹
  exact h.comp (hs.prodMk measurable_id)

omit [MeasurableSpace Ω] [MeasurableSpace X] in
theorem countable_fibers [Countable G] {S : Set Ω} {f : Ω → X}
    (hf : ∀ y : X, {u ∈ S | f u = y}.Countable) (w : Ω → G) (y : X) :
    {u ∈ S | (w u)⁻¹ • f u = y}.Countable := by
  apply (Set.countable_iUnion (fun a : G => hf (a • y))).mono
  intro u hu
  exact Set.mem_iUnion.mpr ⟨w u, hu.1, inv_smul_eq_iff.mp hu.2⟩

variable [Group Γ] [MulAction Γ Ω]

def shift {S : Set Ω} (hS : ∀ γ : Γ, ∀ u : S, γ • u.val ∈ S)
    (γ : Γ) (u : S) : S := ⟨γ • u.val, hS γ u⟩

/-- IU §10.7.5, lines 260–267. The original mover read and Popa output
are inputs, both on the very same invariant domain. -/
theorem receive [Countable Γ] [Countable G] [Countable Q]
    [MeasurableConstSMul Γ Ω] [StandardBorelSpace X] [MeasurableConstSMul G X]
    (μ : Measure Ω) [IsProbabilityMeasure μ] [SMulInvariantMeasure Γ Ω μ]
    (π : G →* Q) (hπ : Function.Surjective π) (F : Subgroup Q)
    (S : Set Ω) (hS : MeasurableSet S) (hfull : ∀ᵐ u ∂μ, u ∈ S)
    (hinv : ∀ γ : Γ, ∀ u : S, γ • u.val ∈ S)
    (f : Ω → X) (hf : Measurable fun u : S => f u.val)
    (hfib : ∀ y : X, {u ∈ S | f u = y}.Countable)
    (hstab : ∀ u : S, (stabilizer G (f u.val)).map π = F)
    (c : Γ → S → D₀ F)
    (old : ∀ γ : Γ, ∀ u : S, ∃ g : G,
      g • f u.val = f (γ • u.val) ∧ Above π F g (c γ u))
    (t : S → D₀ F) (ht : Measurable[inferInstance, ⊤] t) (ρ : Γ →* D₀ F)
    (popa : ∀ γ : Γ, ∀ u : S, c γ u = t (shift hinv γ u) * ρ γ * (t u)⁻¹) :
    let s : S → G := fun u => lift π F hπ (t u)
    Measurable[inferInstance, ⊤] s ∧ (∀ u : S, Above π F (s u) (t u)) ∧
    ∃ w : Ω → G, Measurable[inferInstance, ⊤] w ∧ (∀ u : S, w u = s u) ∧
      (∀ u ∉ S, w u = 1) ∧
      let f' : Ω → X := fun u => (w u)⁻¹ • f u
      (∀ u : S, f' u.val = (s u)⁻¹ • f u.val) ∧
      Measurable (fun u : S => f' u.val) ∧
      (∀ y : X, {u ∈ S | f' u = y}.Countable) ∧
      (∀ u : S, (stabilizer G (f' u.val)).map π = F) ∧
      (∀ γ : Γ, ∀ u : S, ∃ m : G,
        m • f' u.val = f' (γ • u.val) ∧ Above π F m (ρ γ)) ∧
      (∀ γ : ρ.ker, ∀ u : S, ∃ a : π.ker, a • f' u.val = f' (γ • u.val)) ∧
      (∀ u ∈ S, ∀ v ∈ orbit ρ.ker u, v ∈ S ∧ f' v ∈ orbit π.ker (f' u)) ∧
      (∀ᵐ u ∂μ, ∀ γ : ρ.ker, ∃ a : π.ker, a • f' u = f' (γ • u)) := by
  intro s
  have hs : Measurable[inferInstance, ⊤] s := measurable_lift π F hπ ht
  have spec : ∀ u : S, Above π F (s u) (t u) := fun u => lift_spec π F hπ (t u)
  obtain ⟨w, hw, hws, hout⟩ := extend_lift hS hs
  refine ⟨hs, spec, w, hw, hws, hout, ?_⟩
  intro f'
  have hwc (u : S) : Above π F (w u.val) (t u) := hws u ▸ spec u
  have stab (u : S) : (stabilizer G (f' u.val)).map π = F :=
    adjusted_stabilizer (hwc u).choose (hstab u)
  have move (γ : Γ) (u : S) : ∃ m : G,
      m • f' u.val = f' (γ • u.val) ∧ Above π F m (ρ γ) := by
    obtain ⟨g, hg, hc⟩ := old γ u
    exact ⟨_, adjust_mover (hwc u) (hwc (shift hinv γ u)) hg hc (popa γ u)⟩
  have transfer (γ : ρ.ker) (u : S) : ∃ a : π.ker, a • f' u.val = f' (γ • u.val) := by
    obtain ⟨m, hm, hc⟩ := move γ.val u
    rw [MonoidHom.mem_ker.mp γ.property] at hc
    obtain ⟨_, h, _, _, hk, ha⟩ := correct_mover hm hc (stab u)
    exact ⟨⟨m * h⁻¹, hk⟩, ha⟩
  refine ⟨fun u => by dsimp only [f']; rw [hws u],
    measurable_adjustment (hw.comp measurable_subtype_coe) hf,
    countable_fibers hfib w, stab, move, transfer, ?_, ?_⟩
  · intro u hu v hv
    obtain ⟨γ, rfl⟩ := mem_orbit_iff.mp hv
    exact ⟨hinv γ.val ⟨u, hu⟩, mem_orbit_iff.mpr (transfer γ ⟨u, hu⟩)⟩
  · exact hfull.mono fun u hu γ => transfer γ ⟨u, hu⟩

end IUPostPopa
