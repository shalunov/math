import GenericTruth1794

/-! Interpreting sets, ordinals, functions and the full power set.
Names represent elements modulo equality in the generic filter. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension
open Filter Cardinal EastonBV EastonBV.Name EastonBV.SetFormula IU1631
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}} {κ q : Cardinal.{u}}
abbrev ord (B : Type u) [CompleteBooleanAlgebra B] (κ : Cardinal.{u}) : Name B :=
  check (ordPreset κ.ord)
abbrev Same (G : Generic M B) (x y : Name B) : Prop := G.holds (beq x y)
abbrev In (G : Generic M B) (x y : Name B) : Prop := G.holds (mem x y)

theorem subset_formula (x y : Name B) :
    sub x y = ⨅ z, mem z x ⇨ mem z y := by
  apply le_antisymm
  · exact le_iInf fun z => le_himp_iff.mpr (mem_congr_set le_rfl)
  · refine le_iInf fun i => le_himp_iff.mpr ?_
    have w : x.weight i ≤ mem (x.item i) x := le_iSup_of_le i (by rw [beq_refl, inf_top_eq])
    exact (inf_le_inf_left _ w).trans (le_himp_iff.mp (iInf_le _ (x.item i)))

def SubsetIn (G : Generic M B) (x y : Name B) : Prop :=
  ∀ z : Name B, Own M z → In G z x → In G z y

theorem truth_subset (x y : Name B) :
    Truth (sub x y) (fun _ G => SubsetIn G x y) := by
  rw [subset_formula]
  exact Truth.all fun z => (Truth.atom (mem z x)).imp (Truth.atom (mem z y))

theorem truth_power (x : Name B) (κ : Cardinal.{u}) :
    Truth (mem x (Power.name B κ)) (fun _ G => SubsetIn G x (ord B κ)) := by
  rw [Power.mem_name]
  exact truth_subset _ _

theorem extensional (x y : Name B) :
    Truth (beq x y) (fun _ G => SubsetIn G x y ∧ SubsetIn G y x) := by
  rw [beq_iff]
  exact (truth_subset _ _).and (truth_subset _ _)

theorem truth_ord (x : Name B) (κ : Cardinal.{u}) :
    Truth (mem x (ord B κ)) (fun M G => ∃ j : Color κ, Has M j ∧ Same G x (checked B j)) := by
  rw [ord,checkedRoster_mem]
  exact Truth.someS fun j => Truth.atom (beq x (checked B (κ := κ) j))

def Functional (G : Generic M B) (A J F : Name B) : Prop :=
  ∀ i : Name B, Own M i → In G i J →
    ∀ a : Name B, Own M a → In G a A → ∀ b : Name B, Own M b → In G b A →
      In G (pair i a) F ∧ In G (pair i b) F → Same G a b

def Covers (G : Generic M B) (A J F : Name B) : Prop :=
  ∀ a : Name B, Own M a → In G a A →
    ∃ i : Name B, Own M i ∧ In G i J ∧ In G (pair i a) F

def Small (G : Generic M B) (A J : Name B) : Prop :=
  ∃ F : Name B, Own M F ∧ Functional G A J F ∧ Covers G A J F

theorem truth_small (A J : Name B) : Truth (Power.onto A J) (fun _ G => Small G A J) :=
  Truth.some fun F => (Truth.all fun i => (Truth.atom (mem i J)).imp
    (Truth.all fun a => (Truth.atom (mem a A)).imp
      (Truth.all fun b => (Truth.atom (mem b A)).imp
        (((Truth.atom (mem (pair i a) F)).and (Truth.atom (mem (pair i b) F))).imp
          (Truth.atom (beq a b)))))).and
    (Truth.all fun a => (Truth.atom (mem a A)).imp
      (Truth.some fun i => (Truth.atom (mem i J)).and (Truth.atom (mem (pair i a) F))))

def Initial (G : Generic M B) (κ : Cardinal.{u}) : Prop :=
  ¬∃ J : Name B, Own M J ∧ In G J (ord B κ) ∧ Small G (ord B κ) J

theorem initial_of (h : (cardinalCollapseTruth κ : B) = ⊥) :
    ∀ᶠ M in club, ∀ G : Generic M B, Initial G κ :=
  (Truth.some fun J => (Truth.atom (mem J (ord B κ))).and (truth_small (ord B κ) J)).no h

/-- A single ground array of arbitrary names, interpreted pointwise.
Injectivity and surjectivity are tested in the extension. -/
def Enumerates (G : Generic M B) (R : Name B) (f : Color q → Name B) : Prop :=
  (∀ i, Has M i → In G (f i) R) ∧
  (∀ i, Has M i → ∀ j, Has M j → Same G (f i) (f j) → i = j) ∧
  ∀ x : Name B, Own M x → In G x R → ∃ i, Has M i ∧ Same G x (f i)

def Size (G : Generic M B) (R : Name B) (q : Cardinal.{u}) : Prop :=
  ∃ f : Color q → Name B, Own M f ∧ Enumerates G R f

def bij (R : Name B) (f : Color q → Name B) : B :=
  (⨅ i, mem (f i) R) ⊓
  ((⨅ i, ⨅ j, beq (f i) (f j) ⇨ beq (checked B i) (checked B j)) ⊓
  (⨅ x : Name B, mem x R ⇨ ⨆ i, beq x (f i)))

theorem truth_checked (i j : Color q) :
    Truth (beq (checked B i) (checked B j)) (fun _ _ => i = j) := by
  apply Eventually.of_forall
  intro _ G
  constructor
  · intro h
    by_contra ne
    exact G.bot (G.mono (IU1631.distinct ne).le h)
  · rintro rfl
    exact G.mono (beq_refl _).ge G.top

theorem truth_bij (R : Name B) (f : Color q → Name B) :
    Truth (bij R f) (fun _ G => Enumerates G R f) :=
  (Truth.allS fun i => Truth.atom (mem (f i) R)).and
    ((Truth.allS fun i => Truth.allS fun j =>
      (Truth.atom (beq (f i) (f j))).imp (truth_checked i j)).and
    (Truth.all fun x => (Truth.atom (mem x R)).imp
      (Truth.someS fun i => Truth.atom (beq x (f i)))))

theorem bij_top (e : Power.Enumeration B κ q) : bij (Power.name B κ) e.val = ⊤ := by
  refine top_unique (le_inf (le_iInf fun i => ?_) (le_inf
    (le_iInf fun i => le_iInf fun j => le_himp_iff.mpr ?_)
    (le_iInf fun x => le_himp_iff.mpr ?_)))
  · rw [Power.mem_name,e.typed]
  · rcases eq_or_ne i j with rfl|ne
    · rw [beq_refl (checked B i)]; exact le_top
    · rw [e.distinct _ _ ne,inf_bot_eq]; exact bot_le
  · rw [Power.mem_name,top_inf_eq]; exact e.covers x

structure PowerSize (G : Generic M B) (κ q : Cardinal.{u}) : Prop where
  initial : Initial G q
  enumeration : Size G (Power.name B κ) q
  lower : ¬∃ J : Name B, Own M J ∧ In G J (ord B q) ∧ Small G (Power.name B κ) J

theorem power_of (h : Power.Exact B κ q) :
    ∀ᶠ M in club, ∀ G : Generic M B, PowerSize G κ q := by
  obtain ⟨e⟩ := h.enumeration
  have low := (Truth.some fun J => (Truth.atom (mem J (ord B q))).and
    (truth_small (Power.name B κ) J)).no h.lower
  filter_upwards [low,initial_of h.preserved,own e.val,
    (truth_bij _ e.val).yes (bij_top e)] with M hl hi he hb G
  exact ⟨hi G,⟨_,he,hb G⟩,hl G⟩

end IU1794.Extension
end
