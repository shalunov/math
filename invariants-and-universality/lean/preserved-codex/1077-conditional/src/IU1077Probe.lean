import IU1077Witness

set_option autoImplicit false
open scoped Classical Pointwise
namespace IU1077
noncomputable section
open Function MeasureTheory Set Filter InvariantsUniversality.RankCut

abbrev Probe (D : Type) := D × FreeGroup (Fin 2)

theorem bernoulli_cber (G : Type) [Group G] [Countable G] :
    BorelRel (bernoulli G) ∧ ∀ x, {y | bernoulli G x y}.Countable := by
  constructor
  · have he : {p : (G → Bool) × (G → Bool) | bernoulli G p.1 p.2} =
        ⋃ g : G, {p | shift g p.2 = p.1} := by
      ext p
      rw [mem_iUnion]
      rfl
    unfold BorelRel
    rw [he]
    exact MeasurableSet.iUnion fun g =>
      measurableSet_eq_fun ((shift_measurable g).comp measurable_snd) measurable_fst
  intro x
  exact (countable_range fun g => shift g x).mono fun y h =>
    (bernoulli G).symm (show bernoulli G x y from h)

theorem select_borel {W Z : Type} [MeasurableSpace W] [Countable Z] [Nonempty Z]
    (R : W → Z → Prop) (m : ∀ z, MeasurableSet {w | R w z}) (h : ∀ w, ∃ z, R w z) :
    ∃ t : W → Z, (∀ z, MeasurableSet {w | t w = z}) ∧ ∀ w, R w (t w) := by
  obtain ⟨a,ha⟩ := exists_surjective_nat Z
  have hn (w : W) : ∃ n, R w (a n) := by
    obtain ⟨z,hz⟩ := h w
    obtain ⟨n,rfl⟩ := ha z
    exact ⟨n,hz⟩
  refine ⟨fun w => a (Nat.find (hn w)),?_,fun w => Nat.find_spec (hn w)⟩
  intro z
  exact (measurable_find hn fun n => m (a n))
    (Set.to_countable {n : ℕ | a n = z}).measurableSet

variable {J D : Type} [Group J] [Group D]
    {X : Type} [MulAction (Witness J D) X]

def projected (J D : Type) [Group J] [Group D] {Y : Type} [MulAction (Witness J D) Y]
    (y : Y) : Subgroup (J × D) :=
  (MulAction.stabilizer (Witness J D) y).map (witnessMap J D)

theorem normalizes {x : X} {F : Subgroup (J × D)} (w : Witness J D)
    (h : projected J D x = F) (h' : projected J D (w • x) = F) :
    witnessMap J D w ∈ Subgroup.normalizer (F : Set (J × D)) := by
  rw [Subgroup.mem_normalizer_iff_map_conj_eq, ← h]
  have hc : (witnessMap J D).comp (MulAut.conj w).toMonoidHom =
      (MulAut.conj (witnessMap J D w)).toMonoidHom.comp (witnessMap J D) := by
    apply MonoidHom.ext
    intro v
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
      map_mul,map_inv]
  have he := h'.trans h.symm
  unfold projected at he ⊢
  rw [MulAction.stabilizer_smul_eq_stabilizer_map_conj,Subgroup.map_map,hc] at he
  rw [Subgroup.map_map]
  exact he

def admissible (J D : Type) [Group J] [Group D] {Y : Type} [MeasurableSpace Y]
    [MulAction (Witness J D) Y] (f : (Probe D → Bool) → Y) : Prop :=
  Measurable f ∧ (∀ y, {x | f x = y}.Countable) ∧
    ∀ g x, ∃ w : Witness J D, w • f x = f (shift g x)

variable [MeasurableSpace X] [StandardBorelSpace X] [MeasurableConstSMul (Witness J D) X]

omit [StandardBorelSpace X] [MeasurableConstSMul (Witness J D) X] in
theorem probe_test [Countable D]
    (univ : ∀ (Y : Type) [MeasurableSpace Y] [StandardBorelSpace Y] (E : Setoid Y),
      BorelRel E → (∀ y, {z | E y z}.Countable) →
      ∃ f : Y → X, Measurable f ∧ (∀ x, {y | f y = x}.Countable) ∧
        ∀ y z, E y z → MulAction.orbitRel (Witness J D) X (f y) (f z)) :
    ∃ f : (Probe D → Bool) → X, admissible J D f := by
  obtain ⟨m,c⟩ := bernoulli_cber (Probe D)
  obtain ⟨f,mf,cf,h⟩ := univ _ _ m c
  exact ⟨f,mf,cf,fun g x => h (shift g x) x ⟨g,rfl⟩⟩

variable [Infinite J] [IsSimpleGroup J] [Group.FG J] [Group.FG D]

theorem projected_event {f : (Probe D → Bool) → X} (mf : Measurable f)
    (F : Subgroup (J × D)) : MeasurableSet {x | projected J D (f x) = F} := by
  have : Countable (Witness J D) := witness_countable
  have := countable_fg J
  have := countable_fg D
  have m (q : J × D) : MeasurableSet {x | q ∈ projected J D (f x)} := by
    have e : {x | q ∈ projected J D (f x)} =
        ⋃ w : Witness J D, {x | w • f x = f x} ∩ {x | witnessMap J D w = q} := by
      ext x
      rw [mem_iUnion]
      rfl
    rw [e]
    exact MeasurableSet.iUnion fun w =>
      (measurableSet_eq_fun (mf.const_smul w) mf).inter (MeasurableSet.const _)
  simp only [Subgroup.ext_iff,ofPred_forall]
  exact MeasurableSet.iInter fun q => (m q).iff (MeasurableSet.const _)

theorem normalize [Infinite D] (hj : QuasiFinite J) (hd : QuasiFinite D)
    (f : (Probe D → Bool) → X) (hf : admissible J D f) :
    ∃ (F : Subgroup (J × D)) (B : Set (Probe D → Bool)) (u : (Probe D → Bool) → X),
      MeasurableSet B ∧ (∀ᵐ x ∂fair (Probe D), x ∈ B) ∧
      (∀ g x, x ∈ B ↔ shift g x ∈ B) ∧ admissible J D u ∧
      ∀ x ∈ B, projected J D (u x) = F := by
  have : Countable (Witness J D) := witness_countable
  have := countable_subgroups hj hd
  let E (F : Subgroup (J × D)) := {x | ∃ w : Witness J D, projected J D (w • f x) = F}
  have pos : ∃ F, fair (Probe D) (E F) ≠ 0 := by
    by_contra! he
    have h := measure_iUnion_null he
    have heq : (⋃ F, E F) = univ := eq_univ_of_forall fun x =>
      mem_iUnion.mpr ⟨_,1,rfl⟩
    rw [heq,measure_univ] at h
    exact one_ne_zero h
  obtain ⟨F,hF⟩ := pos
  have mb : MeasurableSet (E F) := by
    unfold E
    rw [ofPred_exists]
    exact MeasurableSet.iUnion fun w => projected_event (hf.1.const_smul w) F
  have inv (g : Probe D) (x : Probe D → Bool) : x ∈ E F ↔ shift g x ∈ E F := by
    obtain ⟨w,hw⟩ := hf.2.2 g x
    constructor
    · rintro ⟨v,hv⟩
      exact ⟨v * w⁻¹,by rw [← hw,mul_smul,inv_smul_smul,hv]⟩
    rintro ⟨v,hv⟩
    exact ⟨v*w,by rw [mul_smul,hw,hv]⟩
  have : Infinite (⊤ : Subgroup (Probe D)) := Infinite.of_surjective
    (⊤ : Subgroup (Probe D)).subtype (fun x => ⟨⟨x,trivial⟩,rfl⟩)
  have full := (ergodic_shift ⊤ (E F) mb (fun g _ => ae_of_all _ (inv g))).resolve_left hF
  obtain ⟨t,mt,ht⟩ := select_borel
    (fun x (w : Witness J D) => x ∈ E F → projected J D (w • f x) = F)
    (fun w => mb.imp (projected_event (hf.1.const_smul w) F)) (by
      intro x
      by_cases h : x ∈ E F
      · obtain ⟨w,hw⟩ := h
        exact ⟨w,fun _ => hw⟩
      exact ⟨1,fun h' => (h h').elim⟩)
  let u (x : Probe D → Bool) := t x • f x
  refine ⟨F,E F,u,mb,ae_iff.mpr full,inv,⟨?_,?_,?_⟩,fun x hx => ht x hx⟩
  · let _ : MeasurableSpace (Witness J D) := ⊤
    have mm : Measurable t := measurable_to_countable' mt
    have ma : Measurable (fun p : X × Witness J D => p.2 • p.1) :=
      measurable_from_prod_countable_left fun w => measurable_id.const_smul w
    exact ma.comp (hf.1.prodMk mm)
  · intro y
    apply (countable_iUnion (fun w : Witness J D => hf.2.1 (w⁻¹ • y))).mono
    intro x hx
    exact mem_iUnion.mpr ⟨t x,by rw [← show u x = y from hx]; exact (inv_smul_smul _ _).symm⟩
  intro g x
  obtain ⟨w,hw⟩ := hf.2.2 g x
  refine ⟨t (shift g x) * w * (t x)⁻¹,?_⟩
  unfold u
  rw [mul_smul,inv_smul_smul,mul_smul,hw]

end
end IU1077
