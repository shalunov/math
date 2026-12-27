import CoinUnion824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
open IU16410
namespace Brief824.Degree
open Syntax Indexed UnionCode Approx Run
universe u
variable {M : Sets.{u}} (h : ZF M)

open Relative
def cylinder (M : Sets.{u}) (x s l : M.obj) :=
  nat M l ∧ M.Map s l M.two ∧ Word.begins M x l s
def openCover (M : Sets.{u}) (U x : M.obj) :=
  ∃ s l, M.mem s U ∧ cylinder M x s l
def covered (M : Sets.{u}) (U n t : M.obj) :=
  M.Map t n M.two ∧ ∃ s l, M.mem s U ∧ M.mem l (M.succ n) ∧ cylinder M t s l
/-- Bound every finite truncation of the union of cylinders by 2^(-k). -/
def smallOpen (M : Sets.{u}) (U k : M.obj) :=
  ∀ n, nat M n → ∃ D, (∀ t, covered M U n t → M.mem t D) ∧ ∃ J, packs M k n D J
def coinNull (M : Sets.{u}) (P : M.obj → Prop) :=
  ∀ k, nat M k → ∃ U, smallOpen M U k ∧ ∀ x, real M x → P x → openCover M U x
def positive (M : Sets.{u}) (P : M.obj → Prop) := ¬coinNull M P
def event (M : Sets.{u}) (p x : M.obj) := I M p x x
def aeLe (M : Sets.{u}) (P Q : M.obj → Prop) :=
  coinNull M (fun x => P x ∧ ¬Q x)
def aeEq (M : Sets.{u}) (P Q : M.obj → Prop) := aeLe M P Q ∧ aeLe M Q P
variable {P Q R : M.obj → Prop}

theorem null_sub (a : coinNull M P) (v : ∀ x, real M x → Q x → P x) : coinNull M Q := by
  intro k nk
  obtain ⟨U,u,e⟩ := a k nk
  exact ⟨U,u,fun x rx b => e _ rx (v x rx b)⟩

include h
theorem null_empty (a : ∀ x, real M x → ¬P x) : coinNull M P := by
  intro k nk
  refine ⟨M.empty,?_,fun x rx p => False.elim (a x rx p)⟩
  intro n _
  exact ⟨M.empty,fun _ ⟨_,_,_,v,_⟩ => False.elim (h.empty_spec _ v),M.empty,
    fun _ e => False.elim (h.empty_spec _ e),fun _ _ _ _ _ e => False.elim (h.empty_spec _ e)⟩

theorem null_union (z : choice M) (a : coinNull M P) (b : coinNull M Q) :
    coinNull M (fun x => P x ∨ Q x) := by
  intro k nk
  obtain ⟨U,u,e⟩ := a _ (h.succ_nat nk)
  obtain ⟨V,v,f⟩ := b _ (h.succ_nat nk)
  refine ⟨cup M U V,?_,?_⟩
  · intro n nn
    obtain ⟨A,p,m⟩ := u n nn
    obtain ⟨B,q,l⟩ := v n nn
    refine ⟨_,?_,packs_union h z nk nn m l⟩
    rintro t ⟨g,s,i,c,y,r⟩
    apply (cup_ok h ..).mpr
    exact ((cup_ok h ..).mp c).imp (fun d => p t ⟨g,s,i,d,y,r⟩)
      (fun d => q t ⟨g,s,i,d,y,r⟩)
  · rintro x rx (p|q)
    · obtain ⟨s,l,c,t⟩ := e x rx p
      exact ⟨s,l,(cup_ok h ..).mpr (.inl c),t⟩
    · obtain ⟨s,l,c,t⟩ := f x rx q
      exact ⟨s,l,(cup_ok h ..).mpr (.inr c),t⟩

theorem ae_of (a : ∀ x, real M x → P x → Q x) : aeLe M P Q :=
  null_empty h fun x r e => e.2 (a x r e.1)

theorem ae_of_iff (a : ∀ x, real M x → (P x ↔ Q x)) : aeEq M P Q :=
  ⟨ae_of h fun x r => (a x r).mp,ae_of h fun x r => (a x r).mpr⟩

theorem ae_trans (z : choice M) (a : aeLe M P Q) (b : aeLe M Q R) : aeLe M P R := by
  refine null_sub (null_union h z a b) ?_
  intro x _ e
  by_cases q : Q x
  · exact .inr ⟨q,e.2⟩
  · exact .inl ⟨e.1,q⟩

theorem ae_eq_trans (z : choice M) (a : aeEq M P Q) (b : aeEq M Q R) : aeEq M P R :=
  ⟨ae_trans h z a.1 b.1,ae_trans h z b.2 a.2⟩

theorem positive_split (z : choice M) (p : positive M P) (Q : M.obj → Prop) :
    positive M (fun x => P x ∧ Q x) ∨ positive M (fun x => P x ∧ ¬Q x) := by
  apply Classical.or_iff_not_imp_left.mpr
  intro a b
  apply p
  refine null_sub (null_union h z (Classical.not_not.mp a) b) ?_
  intro x _ t
  by_cases e : Q x
  · exact .inl ⟨t,e⟩
  · exact .inr ⟨t,e⟩
end Brief824.Degree
