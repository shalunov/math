import ActualSecondSignedDTwo

/-! # Complete Boolean embeddings at every cut of the full ground product -/

set_option autoImplicit false
set_option warningAsError true

universe u v

namespace MixedSupport
open Set Order Cardinal EastonGround

/-- A projection admitting exact prescribed refinements. -/
structure Projection (P Q : Type u) [Preorder P] [Preorder Q] where
  read : P → Q
  mono : Monotone read
  lift : ∀ p q, q ≤ read p → ∃ r ≤ p, read r = q
  onto : Function.Surjective read

namespace Projection
variable {P Q R : Type u} [Preorder P] [Preorder Q] [Preorder R]

def comp (e : Projection P Q) (f : Projection Q R) : Projection P R where
  read p := f.read (e.read p)
  mono := f.mono.comp e.mono
  lift := by
    intro p r hr
    obtain ⟨q,hq,h⟩ := f.lift _ r hr
    obtain ⟨p',hp',he⟩ := e.lift p q hq
    exact ⟨p',hp',(congrArg f.read he).trans h⟩
  onto := f.onto.comp e.onto

variable (e : Projection P Q)

theorem regularize_read (U : Q → Prop) (p : P) :
    regularize (fun r => U (e.read r)) p ↔ regularize U (e.read p) := by
  constructor
  · intro h q hq
    obtain ⟨r,hr,he⟩ := e.lift p q hq
    obtain ⟨s,hs,hU⟩ := h r hr
    exact ⟨e.read s,(e.mono hs).trans_eq he,hU⟩
  · intro h r hr
    obtain ⟨q,hq,hU⟩ := h _ (e.mono hr)
    obtain ⟨s,hs,he⟩ := e.lift r q hq
    exact ⟨s,hs,by change U (e.read s); rw [he]; exact hU⟩

def pull (b : PosetRO Q) : PosetRO P :=
  ⟨⟨e.read ⁻¹' roSet b,fun _ _ h => (b : LowerSet Q).lower (e.mono h)⟩,by
    unfold Heyting.IsRegular
    ext p
    exact (lower_mem_double _ _).trans
      ((e.regularize_read (fun q => q ∈ roSet b) p).trans (regularize_roSet b _))⟩

theorem read_condition (p : P) (b : PosetRO Q) :
    condition p ≤ e.pull b ↔ condition (e.read p) ≤ b := by
  rw [condition_le_iff,condition_le_iff]
  rfl

theorem pull_le_pull {a b : PosetRO Q} : e.pull a ≤ e.pull b ↔ a ≤ b := by
  constructor
  · intro h q hq
    obtain ⟨p,rfl⟩ := e.onto q
    exact h (show p ∈ roSet (e.pull a) from hq)
  · intro h p hp
    exact h (show e.read p ∈ roSet a from hp)

theorem pull_injective : Function.Injective e.pull := by
  intro a b h
  exact le_antisymm (e.pull_le_pull.mp h.le) (e.pull_le_pull.mp h.ge)

theorem pull_comp (f : Projection Q R) (a : PosetRO R) :
    (e.comp f).pull a = e.pull (f.pull a) := rfl

theorem pull_inf (a b : PosetRO Q) : e.pull (a ⊓ b) = e.pull a ⊓ e.pull b := rfl

theorem pull_top : e.pull ⊤ = ⊤ := rfl

theorem pull_bot : e.pull ⊥ = ⊥ := rfl

theorem pull_compl (a : PosetRO Q) : e.pull aᶜ = (e.pull a)ᶜ := by
  apply Heyting.Regular.coe_injective
  ext p
  change e.read p ∈ (a.valᶜ : LowerSet Q) ↔ p ∈ ((e.pull a).valᶜ : LowerSet P)
  rw [lower_mem_hnot,lower_mem_hnot]
  constructor
  · exact fun h _ hr => h _ (e.mono hr)
  · intro h q hq
    obtain ⟨r,hr,he⟩ := e.lift _ q hq
    rw [← he]
    exact h r hr

theorem pull_sup (a b : PosetRO Q) : e.pull (a ⊔ b) = e.pull a ⊔ e.pull b := by
  apply compl_injective
  rw [← e.pull_compl,compl_sup,e.pull_inf,e.pull_compl,e.pull_compl,compl_sup]

theorem pull_himp (a b : PosetRO Q) : e.pull (a ⇨ b) = e.pull a ⇨ e.pull b := by
  rw [himp_eq,himp_eq,e.pull_sup,e.pull_compl]

theorem pull_iSup {J : Type v} (a : J → PosetRO Q) :
    e.pull (⨆ j, a j) = ⨆ j, e.pull (a j) := by
  apply Heyting.Regular.coe_injective
  ext p
  change e.read p ∈ roSet (⨆ j, a j) ↔ p ∈ roSet (⨆ j, e.pull (a j))
  rw [roSet_iSup_any,roSet_iSup_any]
  exact (e.regularize_read (fun q => ∃ j, q ∈ roSet (a j)) p).symm

theorem pull_iInf {J : Type v} (a : J → PosetRO Q) :
    e.pull (⨅ j, a j) = ⨅ j, e.pull (a j) := by
  apply Heyting.Regular.coe_injective
  ext p
  change e.read p ∈ roSet (⨅ j, a j) ↔ p ∈ roSet (⨅ j, e.pull (a j))
  simp only [← condition_le_iff,le_iInf_iff,e.read_condition]

end Projection

variable {I : Type u} (Q : I → Type u) [∀ i, Preorder (Q i)]

/-- Restriction to a single original coordinate. -/
noncomputable def coordinate [∀ i, Nonempty (Q i)] (i : I) :
    Projection ((j : I) → Q j) (Q i) where
  read p := p i
  mono := fun _ _ h => h i
  lift := by
    classical
    intro p q hq
    refine ⟨Function.update p i q,?_,Function.update_self ..⟩
    intro j
    by_cases h : j = i
    · subst j
      rw [Function.update_self]
      exact hq
    · rw [Function.update_of_ne h]
  onto := by
    classical
    intro q
    exact ⟨Function.update (fun j => Classical.choice (inferInstance : Nonempty (Q j))) i q,
      Function.update_self ..⟩

/-- A cut has all coordinates in its index set. -/
abbrev Cut (A : Set I) := (i : A) → Q i

noncomputable def restrict [∀ i, Nonempty (Q i)] (A : Set I) :
    Projection ((i : I) → Q i) (Cut Q A) where
  read p i := p i
  mono := fun _ _ h i => h i
  lift := by
    classical
    intro p q hq
    refine ⟨fun i => if hi : i ∈ A then q ⟨i,hi⟩ else p i,?_,?_⟩
    · intro i
      dsimp only
      split
      · exact hq ⟨i,by assumption⟩
      · exact le_rfl
    · funext i
      exact dite_eq_left i.property
  onto := by
    classical
    intro q
    refine ⟨fun i => if hi : i ∈ A then q ⟨i,hi⟩ else Classical.choice inferInstance,?_⟩
    funext i
    exact dite_eq_left i.property

noncomputable abbrev head [LinearOrder I] [∀ i, Nonempty (Q i)] (i : I) :
    Projection ((j : I) → Q j) ((j : Set.Iio i) → Q j) := restrict Q (Iio i)

end MixedSupport
