import IU1636Extension

/-! Boolean truth values for predicates on the family of all quotients.
The local truth lemma below only transfers properties whose truth value
has been constructed. No ambient completeness of a filter is assumed. -/
noncomputable section
namespace IU.Model1636.Extension
open EastonBV EastonBV.Name IU1632
open scoped Classical
variable {A : Type} [CompleteBooleanAlgebra A]

theorem detected {a b : A} (h : ∀ V : Ultra A, V.holds a → V.holds b) : a ≤ b := by
  by_contra hn
  have he : ⊥ < a ⊓ bᶜ := bot_lt_iff_ne_bot.mpr fun e => hn (by
    calc a = a ⊓ (b ⊔ bᶜ) := by rw [sup_compl_eq_top,inf_top_eq]
         _ ≤ b := by rw [inf_sup_left,e,sup_bot_eq];exact inf_le_right)
  obtain ⟨V,hV⟩ := Ultra.through he
  exact (V.neg _).mp (V.up inf_le_right hV) (h V (V.up inf_le_left hV))

def Local (P : Ultra A → Prop) := ∃ b : A, ∀ V, P V ↔ V.holds b
def SectionName (f : ∀ V : Ultra A, Obj V) := ∃ a : Name A, ∀ V, f V = obj V a

namespace Local
variable {P Q : Ultra A → Prop} {S : ∀ V : Ultra A, Obj V → Prop}

theorem same (h : Local P) (e : ∀ V, P V ↔ Q V) : Local Q := by
  obtain ⟨b,h⟩ := h
  exact ⟨b,fun V => (e V).symm.trans (h V)⟩

theorem and (h : Local P) (k : Local Q) : Local (fun V => P V ∧ Q V) := by
  obtain ⟨b,h⟩ := h
  obtain ⟨a,k⟩ := k
  exact ⟨b ⊓ a,fun V => by dsimp only;rw [both,h,k]⟩

theorem imp (h : Local P) (k : Local Q) : Local (fun V => P V → Q V) := by
  obtain ⟨b,h⟩ := h
  obtain ⟨a,k⟩ := k
  exact ⟨b ⇨ a,fun V => by dsimp only;rw [implies,h,k]⟩

theorem neg (h : Local P) : Local (fun V => ¬P V) := by
  obtain ⟨b,h⟩ := h
  exact ⟨bᶜ,fun V => by dsimp only;rw [V.neg,h]⟩

theorem iff (h : Local P) (k : Local Q) : Local (fun V => P V ↔ Q V) :=
  ((h.imp k).and (k.imp h)).same fun _ => iff_iff_implies_and_implies.symm

theorem lift (h : ∀ x : Name A, Local (fun V => S V (obj V x))) :
    ∃ f : Name A → A, Stable f ∧ ∀ x V, S V (obj V x) ↔ V.holds (f x) := by
  unfold Local at h
  choose f hf using h
  dsimp only at hf
  refine ⟨f,fun x y => detected fun V hv => ?_,hf⟩
  obtain ⟨he,hx⟩ := (both V).mp hv
  rw [← hf,← (eq_obj V).mpr he,hf]
  exact hx

theorem all (h : ∀ x : Name A, Local (fun V => S V (obj V x))) :
    Local (fun V => ∀ x, S V x) := by
  obtain ⟨f,hf,e⟩ := lift h
  exact ⟨⨅ x, f x,fun V => all_iff V hf fun x => e x V⟩

theorem ex (h : ∀ x : Name A, Local (fun V => S V (obj V x))) :
    Local (fun V => ∃ x, S V x) := by
  obtain ⟨f,hf,e⟩ := lift h
  exact ⟨⨆ x, f x,fun V => ex_iff V hf fun x => e x V⟩

theorem select (h : ∀ x : Name A, Local (fun V => S V (obj V x))) :
    ∃ x : Name A, ∀ V, (∃ t, S V t) → S V (obj V x) := by
  obtain ⟨f,hf,e⟩ := lift h
  obtain ⟨x,hx⟩ := Raw.maximum f hf
  refine ⟨x,fun V hv => (e x V).mpr ?_⟩
  rw [hx]
  exact (ex_iff V hf (Q := S V) fun t => e t V).mp hv

theorem cut (h : ∀ x : Name A, Local (fun V => S V (obj V x))) (D : Name A) :
    ∃ T : Name A, ∀ V x, x ∈ obj V T ↔ x ∈ obj V D ∧ S V x := by
  obtain ⟨f,hf,e⟩ := lift h
  refine ⟨restrictSet D f,fun V x => ?_⟩
  obtain ⟨x,rfl⟩ := onto V x
  rw [mem_obj,restrict_eq hf,both,mem_obj,e]

theorem finite (h : ∀ x : Name A, Local (fun V => S V (obj V x)))
    (g : ∀ n : ℕ, ∀ V, S V (obj V (vn n))) :
    ∀ V, ∀ x ∈ omega V, S V x := by
  obtain ⟨f,hf,e⟩ := lift h
  intro V
  refine (forall_mem V (listName vn) hf (Q := S V) (fun x => e x V)).mpr
    (V.up (le_iInf fun i => le_himp_iff.mpr ?_) V.top)
  change _ ≤ f (vn i)
  exact detected fun W _ => (e _ W).mp (g i W)

theorem bits (h : ∀ x : Name A, Local (fun V => S V (obj V x)))
    (g : ∀ n : ℕ, ∀ V, S V (obj V (num n))) :
    ∀ V, ∀ x ∈ naturals V, S V x := by
  obtain ⟨f,hf,e⟩ := lift h
  exact fun V => (forall_nat V hf (Q := S V) (fun x => e x V)).mpr
    (V.up (le_iInf fun i => detected fun W _ => (e _ W).mp (g i W)) V.top)
end Local
end IU.Model1636.Extension
