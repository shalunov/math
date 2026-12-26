import IU892DUnaryMatch

/-! One internally chosen conditioned list at every pair of
indices. The budget-to-rate rule is independent of the level. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000

open FirstOrder Language
namespace IU.SmallTests
universe u
variable {M : Type u} [L.Structure M]

namespace DMeasure
variable {w c r f g h q i j k m n x y z a b s t u v o d mu G F : M}


open Paste
variable {J Q L : M}

def USlot (J Q c mu w i L : M) : Prop :=
  ∃ p k d, PairAt J i p k ∧ Get Q p d ∧ UnaryPlan L d k c mu w

theorem slotD {α : Type*} (J Q c mu w i L : α) :
    D fun e : α → M => USlot (e J) (e Q) (e c) (e mu) (e w) (e i) (e L) := by
  unfold USlot
  apply D.ex; apply D.ex; apply D.ex; apply D.conj; apply dPairAt; apply D.conj
  apply D.Get; apply D.UnaryPlan

theorem ulength (h : USlot J Q c mu w i L) : ∃ b, b ∈ₘ w ∧ Positive b ∧ Graph L b := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,n,_,_,hn,hp,hL,_⟩ := h
  exact ⟨n,hn,hp,hL⟩

theorem unary_bank (Z : ZF M) (hw : Omega w) (ad : AD w) (hc : CantorSpace c w)
    (hm : Probability mu c w) (hQ : MapTo Q w w) :
    ∃ A, BankAt A w ∧ ∀ i k d L, Get Q i d → ListAt A i k L → UnaryPlan L d k c mu w := by
  obtain ⟨J,hJ,inj⟩ := Grouped.bijection Z hw
  obtain ⟨W,_,_,hW,hW',_⟩ := Pairing.enumerations Z hw
  obtain ⟨p,hp⟩ := Z.product w c
  obtain ⟨R,_,hr⟩ := Z.relation hp (fun e => ∃ l,
    USlot (e (par J)) (e (par Q)) (e (par c)) (e (par mu)) (e (par w)) (e fstV) l ∧
      UCode (e (par J)) (e (par W)) (e (par c)) (e sndV) l)
    (by apply D.ex; apply D.conj; apply slotD; apply uCodeD)
  change ∀ i y, Get R i y ↔ i ∈ₘ w ∧ y ∈ₘ c ∧
    ∃ l, USlot J Q c mu w i l ∧ UCode J W c y l at hr
  obtain ⟨Y,hY,hchoose⟩ := choose_reals Z hw ad hc (A := R) (by
    intro i hi
    obtain ⟨m,k,hm',hk,hpair⟩ := hJ.read hi
    obtain ⟨d,hd⟩ := hQ.total hm'
    obtain ⟨L,hL⟩ := unary_plan Z hw hc hm (hQ.range hd) hk
    obtain ⟨_,_,_,_,hl⟩ := id hL
    obtain ⟨y,hy,code⟩ := unary_code Z hw hc hJ ⟨hW,hW'⟩ hk hl
    exact ⟨y,hy,(hr i y).mpr ⟨hi,hy,L,⟨m,k,d,hpair,hd,hL⟩,code⟩⟩)
  obtain ⟨F,hF,he⟩ := Grouped.build Z w (fun e => ∃ y, Get (e (par Y)) (e fstV) y ∧
      UCode (e (par J)) (e (par W)) (e (par c)) y (e sndV))
    (by apply D.ex; apply D.conj; apply D.Get; apply uCodeD) (by
      intro i hi
      obtain ⟨y,hy⟩ := hY.total hi
      obtain ⟨_,_,L,_,code⟩ := (hr i y).mp (hchoose _ _ hy)
      refine ⟨L,⟨y,hy,code⟩,?_⟩
      rintro L' ⟨y',hy',code'⟩
      have e := hY.single hy' hy
      subst y'
      exact UCode.unique Z code' code)
  change ∀ i l, Get F i l → ∃ y, Get Y i y ∧ UCode J W c y l at he
  have h (i l : M) (e : Get F i l) : USlot J Q c mu w i l := by
    obtain ⟨y,hy,code⟩ := he i l e
    obtain ⟨_,_,_,hL,code'⟩ := (hr i y).mp (hchoose _ _ hy)
    exact code'.unique Z code ▸ hL
  obtain ⟨A,hA,read⟩ := unpair_bank Z hw hJ inj hF (fun i l h' => ulength (h i l h'))
  refine ⟨A,hA,?_⟩
  rintro i k d L hd ⟨g,hg,hL⟩
  obtain ⟨p,hp⟩ := hJ.hit Z (hQ.1.domain hd) ((hA.2.1 i g hg).domain hL)
  obtain ⟨i',k',d',hp',hd',plan⟩ := h p L ((read p i k L hp).mp ⟨g,hg,hL⟩)
  obtain ⟨rfl,rfl⟩ := hp.unique hp' hJ
  exact hQ.single hd' hd ▸ plan

#check unary_bank
#print axioms unary_bank
end DMeasure
end IU.SmallTests
