import Support

open Set Filter Function Cardinal
open scoped Classical
namespace Pins
noncomputable section
universe u x y
variable {X : Type x} {Y : Type y}

/-- Inclusion of the two enumerated sets of F-classes. -/
def Incl (F : Setoid X) (a b : ℕ → X) : Prop :=
  ∀ i, ∃ j, F.r (a i) (b j)

theorem Incl.trans {F : Setoid X} {a b c : ℕ → X} (h : Incl F a b) (k : Incl F b c) :
    Incl F a c := by
  intro i
  obtain ⟨j,hj⟩ := h i
  obtain ⟨l,hl⟩ := k j
  exact ⟨l,F.trans hj hl⟩

def jump (F : Setoid X) : Setoid (ℕ → X) where
  r a b := Incl F a b ∧ Incl F b a
  iseqv := ⟨fun _ => ⟨fun i => ⟨i,F.refl _⟩,fun i => ⟨i,F.refl _⟩⟩,
    fun h => h.symm,fun h k => ⟨h.1.trans k.1,k.2.trans h.2⟩⟩

def Comparable (F : Setoid X) (a b : ℕ → X) : Prop := Incl F a b ∨ Incl F b a

def Hom (F : Setoid X) (H : Set (ℕ → X)) : Prop :=
  (∀ a ∈ H, ∀ b ∈ H, ¬ (jump F).r a b → ¬ Comparable F a b) ∨
  (∀ a ∈ H, ∀ b ∈ H, ¬ (jump F).r a b → Comparable F a b)

def restrictE (E : Setoid Y) (H : Set Y) : Setoid H := Setoid.comap Subtype.val E

theorem comparable_symm (F : Setoid X) (a b : ℕ → X) :
    Comparable F a b ↔ Comparable F b a := or_comm

theorem comparable_invariant (F : Setoid X) {a a' b b' : ℕ → X}
    (ha : (jump F).r a a') (hb : (jump F).r b b') :
    Comparable F a b ↔ Comparable F a' b' := by
  constructor
  · rintro (k|k)
    · exact Or.inl (ha.2.trans (k.trans hb.1))
    · exact Or.inr (hb.2.trans (k.trans ha.1))
  · rintro (k|k)
    · exact Or.inl (ha.1.trans (k.trans hb.2))
    · exact Or.inr (hb.1.trans (k.trans ha.2))

variable [MeasurableSpace X]

theorem meas_incl (F : Setoid X) (mF : MeasurableSet {p : X × X | F.r p.1 p.2}) :
    MeasurableSet {p : (ℕ → X) × (ℕ → X) | Incl F p.1 p.2} := by
  have e : {p : (ℕ → X) × (ℕ → X) | Incl F p.1 p.2} =
      ⋂ i, ⋃ j, {p | F.r (p.1 i) (p.2 j)} := by ext; simp [Incl]
  rw [e]
  exact MeasurableSet.iInter fun i => MeasurableSet.iUnion fun j =>
    mF.preimage (f := fun p : (ℕ → X) × (ℕ → X) => (p.1 i,p.2 j))
      (((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply j).comp measurable_snd))

theorem meas_jump (F : Setoid X) (mF : MeasurableSet {p : X × X | F.r p.1 p.2}) :
    MeasurableSet {p : (ℕ → X) × (ℕ → X) | (jump F).r p.1 p.2} :=
  (meas_incl F mF).inter ((meas_incl F mF).preimage measurable_swap)

theorem meas_comparable (F : Setoid X) (mF : MeasurableSet {p : X × X | F.r p.1 p.2}) :
    MeasurableSet {p : (ℕ → X) × (ℕ → X) | Comparable F p.1 p.2} :=
  (meas_incl F mF).union ((meas_incl F mF).preimage measurable_swap)

theorem meas_restrictE (F : Setoid X) (mF : MeasurableSet {p : X × X | F.r p.1 p.2})
    (H : Set X) : MeasurableSet {p : H × H | (restrictE F H).r p.1 p.2} :=
  mF.preimage ((measurable_subtype_coe.comp measurable_fst).prodMk
    (measurable_subtype_coe.comp measurable_snd))

def diagonal (X : Type x) : Set (ℕ → X) := {a | ∀ i, a i = a 0}

theorem diagonal_meas [StandardBorelSpace X] : MeasurableSet (diagonal X) := by
  have e : diagonal X = ⋂ i, {a : ℕ → X | a i = a 0} := by ext; simp [diagonal]
  rw [e]
  exact MeasurableSet.iInter fun i => measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply 0)

omit [MeasurableSpace X] in
theorem diagonal_exact (F : Setoid X) {a b : ℕ → X} (ha : a ∈ diagonal X) (hb : b ∈ diagonal X) :
    Incl F a b ↔ F.r (a 0) (b 0) := by
  constructor
  · intro h
    obtain ⟨j,hj⟩ := h 0
    rwa [hb j] at hj
  · intro h i
    exact ⟨0,(ha i).symm ▸ h⟩

omit [MeasurableSpace X] in
theorem diagonal_hom (F : Setoid X) : Hom F (diagonal X) := by
  left
  intro a ha b hb hn h
  apply hn
  have e := diagonal_exact F ha hb
  have d := diagonal_exact F hb ha
  rcases h with h|h
  · exact ⟨h,d.mpr (F.symm (e.mp h))⟩
  · exact ⟨e.mpr (F.symm (d.mp h)),h⟩

/-- Singleton ranges are pairwise incomparable on inequivalent points.
Take the zeroth entry of a name on this Borel restriction to recover
a representative on exactly the same small forcing. -/
theorem reverse_bound [StandardBorelSpace X] (F : Setoid X) (κ : Cardinal.{u})
    (h : ∀ H : Set (ℕ → X), MeasurableSet H → Hom F H → Supports κ (restrictE (jump F) H)) :
    Supports κ F := by
  intro P _ _ t ht htt
  let c : X → diagonal X := fun x => ⟨fun _ => x,fun _ => rfl⟩
  have mc : Measurable c := by
    have m : Measurable (fun x : X => fun _ : ℕ => x) := measurable_pi_iff.mpr fun _ => measurable_id
    exact m.subtype_mk
  let r : diagonal X → X := fun a => a.val 0
  have mr : Measurable r := (measurable_pi_apply 0).comp measurable_subtype_coe
  have hcc : Eqv (restrictE (jump F) (diagonal X)) (fun a => c (t a)) (fun a => c (t a)) :=
    htt.mono fun _ e => ⟨fun _ => ⟨0,e⟩,fun _ => ⟨0,F.symm e⟩⟩
  have extract (a b : diagonal X) (e : (restrictE (jump F) (diagonal X)).r a b) : F.r (r a) (r b) :=
    (diagonal_exact F a.property b.property).mp e.1
  obtain ⟨Q,ord,ne,hQ,s,hs,hss,hcs⟩ :=
    h _ diagonal_meas (diagonal_hom F) P _ (ht.comp mc) hcc
  exact ⟨Q,ord,ne,hQ,fun a => r (s a),hs.comp mr,
    hss.mono (fun _ e => extract _ _ e),hcs.mono (fun _ e => extract _ _ e)⟩

end
end Pins

#print axioms Pins.meas_jump
#print axioms Pins.meas_comparable
#print axioms Pins.comparable_invariant
#print axioms Pins.reverse_bound
