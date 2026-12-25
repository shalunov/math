import IUGregoryActualIndependentBooleanProductCore
import Mathlib.Data.Set.Countable

universe u v w z

namespace InvariantsUniversality.HomogeneousHost
open Set Function
open scoped Classical
noncomputable section
set_option maxHeartbeats 650000

variable {B : Type u} {C : Type v} {D : Type w} {K : Type z}
  [CompleteBooleanAlgebra B] [CompleteBooleanAlgebra C] [CompleteBooleanAlgebra D]

/-- Countably many possibly inactive Boolean-valued rows. The index
set of bits is arbitrary at this algebraic step. -/
structure BooleanRoster (B : Type u) (K : Type z) where
  live : ℕ→B
  bit : ℕ→K→B

namespace BooleanRoster
variable (X : BooleanRoster B K)

def word (i : ℕ) (r : K→Bool) : B :=
  ⨅ k,if r k then X.bit i k else (X.bit i k)ᶜ

def reads (i : ℕ) (r : K→Bool) : B := X.live i ⊓ X.word i r

def hasWord (r : K→Bool) : B := ⨆ i,X.reads i r

def possible : Set (K→Bool) := {r | X.hasWord r≠⊥}

theorem le_word_iff {a : B} {i : ℕ} {r : K→Bool} :
    a≤X.word i r ↔ ∀ k,a ≤ (if r k then X.bit i k else (X.bit i k)ᶜ) :=
  le_iInf_iff

end BooleanRoster

namespace IndependentBooleanProduct
variable (P : IndependentBooleanProduct B C D)
variable (X : BooleanRoster B K) (Y : BooleanRoster C K)

def sameWord (i j : ℕ) : D := ⨅ k,P.sameBit (X.bit i k) (Y.bit j k)

def Covers : Prop :=
  ∀ i,P.left (X.live i) ≤ ⨆ j,P.right (Y.live j)⊓P.sameWord X Y i j

theorem sameWord_flip (i j : ℕ) : P.flip.sameWord Y X j i=P.sameWord X Y i j :=
  congrArg iInf (funext fun k=>P.sameBit_flip (X.bit i k) (Y.bit j k))

private theorem constWord_on_rectangle {i j : ℕ} {a : B} {b : C}
    (ha : a≠⊥) (hb : b≠⊥) (h : P.left a ⊓ P.right b≤P.sameWord X Y i j) :
    ∃ r : K→Bool,a≤X.word i r ∧ b≤Y.word j r := by
  let r (k : K) : Bool := decide (a≤X.bit i k)
  refine ⟨r,(X.le_word_iff).mpr ?_,(Y.le_word_iff).mpr ?_⟩
  · intro k
    have d := P.sameBit_decide ha hb (h.trans (iInf_le _ k))
    by_cases hk : a≤X.bit i k
    · simp [r,hk]
    · have e := (d.resolve_left fun H=>hk H.1).1
      simpa [r,hk] using e
  · intro k
    have d := P.sameBit_decide ha hb (h.trans (iInf_le _ k))
    by_cases hk : a≤X.bit i k
    · have e := P.sameBit_left_true ha hk (h.trans (iInf_le _ k))
      simpa [r,hk] using e
    · have e := (d.resolve_left fun H=>hk H.1).2
      simpa [r,hk] using e

private theorem constWord_unique {i : ℕ} {a : B} {r s : K→Bool}
    (ha : a≠⊥) (hr : a≤X.word i r) (hs : a≤X.word i s) : r=s := by
  funext k
  have hrₖ := (X.le_word_iff).mp hr k
  have hsₖ := (X.le_word_iff).mp hs k
  cases er : r k <;> cases es : s k
  · rfl
  · exfalso
    have he₁ : a≤(X.bit i k)ᶜ := by simpa [er] using hrₖ
    have he₂ : a≤X.bit i k := by simpa [es] using hsₖ
    exact ha (bot_unique ((le_inf he₂ he₁).trans_eq inf_compl_eq_bot'))
  · exfalso
    have he₁ : a≤X.bit i k := by simpa [er] using hrₖ
    have he₂ : a≤(X.bit i k)ᶜ := by simpa [es] using hsₖ
    exact ha (bot_unique ((le_inf he₁ he₂).trans_eq inf_compl_eq_bot'))
  · rfl

/-- Two-sided products are genuinely independent. Given any nonzero
condition on each side, matching the first indicated row can be
refined to one single product rectangle, with one right index. -/
theorem cover_refine (H : P.Covers X Y) {i : ℕ} {a : B} {b : C}
    (ha : a≠⊥) (hb : b≠⊥) (alive : a≤X.live i) :
    ∃ (j : ℕ) (a' : B) (b' : C),a'≠⊥ ∧ b'≠⊥ ∧ a'≤a ∧ b'≤b ∧
      b'≤Y.live j ∧ P.left a'⊓P.right b'≤P.sameWord X Y i j := by
  let d := P.left a⊓P.right b
  have hd : d≠⊥ := P.nonzero ha hb
  have hS : d≤⨆ j,P.right (Y.live j)⊓P.sameWord X Y i j :=
    (inf_le_of_left_le (OrderHomClass.monotone P.left alive)).trans (H i)
  have hcut : d=⨆ j,d⊓(P.right (Y.live j)⊓P.sameWord X Y i j) := by
    rw [←inf_iSup_eq,inf_eq_left.mpr hS]
  have hn : ∃ j,d⊓(P.right (Y.live j)⊓P.sameWord X Y i j)≠⊥ := by
    by_contra! hc
    exact hd (hcut.trans (iSup_eq_bot.mpr hc))
  obtain ⟨j,hj⟩:=hn
  obtain ⟨a',b',ha',hb',cut⟩:=P.rectangle _ hj
  have cd : P.left a'⊓P.right b'≤d := cut.trans inf_le_left
  have cm : P.left a'⊓P.right b'≤P.right (Y.live j)⊓P.sameWord X Y i j :=
    cut.trans inf_le_right
  exact ⟨j,a',b',ha',hb',P.left_reflect_rectangle hb' (cd.trans inf_le_left),
    P.right_reflect_rectangle ha' (cd.trans inf_le_right),
    P.right_reflect_rectangle ha' (cm.trans inf_le_left),cm.trans inf_le_right⟩

theorem word_possible_forces_other (H : P.Covers X Y) {r : K→Bool}
    (hr : r∈X.possible) : Y.hasWord r=⊤ := by
  change (⨆ i,X.reads i r)≠⊥ at hr
  have hex : ∃ i,X.reads i r≠⊥ := by
    by_contra! h
    exact hr (iSup_eq_bot.mpr h)
  obtain ⟨i,hi⟩:=hex
  by_contra hN
  let b := (Y.hasWord r)ᶜ
  have hb : b≠⊥ := by simpa [b] using hN
  obtain ⟨j,a',b',ha',hb',aCut,bCut,live,eq⟩:=
    P.cover_refine X Y H hi hb (show X.reads i r≤X.live i from inf_le_left)
  obtain ⟨s,ar,br⟩:=P.constWord_on_rectangle X Y ha' hb' eq
  have er : s=r := constWord_unique X ha' ar (aCut.trans inf_le_right)
  apply hb'
  apply bot_unique
  have hm : b'≤Y.hasWord r := le_iSup_of_le j (le_inf live (er ▸ br))
  exact (le_inf hm bCut).trans_eq inf_compl_eq_bot'

/-- Raw possible support and Boolean membership coincide, and the
latter truth value is already one for each possible ground word. -/
theorem word_same_ground_support [Nontrivial B] [Nontrivial C] (H : P.Covers X Y)
    (G : P.flip.Covers Y X) : X.possible=Y.possible ∧
      (∀ r∈X.possible,X.hasWord r=⊤ ∧ Y.hasWord r=⊤) := by
  have lr (r) (h : r∈X.possible) : r∈Y.possible := by
    change Y.hasWord r≠⊥
    rw [P.word_possible_forces_other X Y H h]
    exact top_ne_bot
  have rl (r) (h : r∈Y.possible) : r∈X.possible := by
    change X.hasWord r≠⊥
    rw [P.flip.word_possible_forces_other Y X G h]
    exact top_ne_bot
  exact ⟨le_antisymm lr rl,fun r h=>
    ⟨P.flip.word_possible_forces_other Y X G (lr r h),P.word_possible_forces_other X Y H h⟩⟩

/-- Every active row can be decided to one of the ground support
words on a dense family of conditions. This is not an assertion
that the possibly uncountable support can be read at a ground point. -/
theorem row_locally_in_ground_support [Nontrivial C] (H : P.Covers X Y) (i : ℕ) :
    X.live i≤⨆ r : X.possible,X.word i r.val := by
  let v := ⨆ r : X.possible,X.word i r.val
  change X.live i≤v
  by_contra hn
  let a := X.live i⊓vᶜ
  have ha : a≠⊥ := inf_compl_nonzero hn
  obtain ⟨j,a',b',ha',hb',cut,_hTop,_live,eq⟩:=
    P.cover_refine X Y H ha (top_ne_bot : (⊤ : C)≠⊥) (show a≤X.live i from inf_le_left)
  obtain ⟨r,ar,_br⟩:=P.constWord_on_rectangle X Y ha' hb' eq
  have h : r∈X.possible := by
    intro hbot
    apply ha'
    exact bot_unique ((le_inf (cut.trans inf_le_left) ar).trans ((le_iSup _ i).trans_eq hbot))
  have av : a'≤v := le_iSup_of_le ⟨r,h⟩ ar
  exact ha' (bot_unique ((le_inf av (cut.trans inf_le_right)).trans_eq inf_compl_eq_bot'))

end IndependentBooleanProduct
end
end InvariantsUniversality.HomogeneousHost
