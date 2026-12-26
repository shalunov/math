import IU892RestrictionCut
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1300000
noncomputable section
namespace IU892Transfer
open IU.SmallTests IU.SmallTests.DMeasure
open IU823FO (N S plus)
universe u
variable {X : Type u} [L.Structure X] {w c mu f g F G a b d v x y z i j k m n t s u' H U V R T : X}
variable (Z : ZF X) (hw : Omega w) (hc : CantorSpace c w) (hm : Probability mu c w)
local notation "B" => native Z hw

open IU.SmallTests.Grouped IU.SmallTests.Paste
open IU821FO (pow pow_pos)
variable {J A W P K h : X} (ad : AD w)
variable {Q X' L Y D' : X}

open IU823FO (leP leQ ll ltS Sle nlt split_lt total refl next trans tll llt)
variable {o r p q l E D₀ ν κ : X}

include Z hw hm in
theorem lift_bound {p q : N B} (r : AboveMass Z hw mu k p q)
    (m n : N B) (t : PositiveAt mu a m.v n.v) :
    RatioAt mu k a (times m q).v (times n p).v w := by
  have hn := as_pos Z hw (n:=n) (t.ratCode hm).2.2
  refine (ratio_read Z hw hm _ _).mpr ⟨time_pos hn r.1,p,q,r,?_⟩
  rw [times_rotate m q p,times_assoc,times_assoc]
  exact (pos_scale Z hw hm m n _ hn (time_pos r.1 r.2.1)).mpr t

include Z hw hm in
theorem ratio_strict (ba : BorelSet a c w) (bk : BorelSet k c w) (ak : Sub a k)
    (i j : N B) (h : RatioAt mu k a i.v j.v w) : i < j := by
  obtain ⟨j0,p,q,b,t⟩ := (ratio_read Z hw hm i j).mp h
  refine (split_lt _ _).resolve_right fun e => b.2.2 (pos_le Z hw hm b.2.1 ?_
    (hm.mono Z hw ba bk ak t))
  rw [times_comm p (times j q),times_rotate j q p]
  exact times_le _ (times_le _ e)

include Z hw hm in
theorem ratio_up (i j : N B) (h : RatioAt mu k a i.v j.v w) :
    ∃ m n, RatioAt mu k a m n w ∧ RatLess i.v j.v m n := by
  obtain ⟨_,p,q,b,r,g,t⟩ := (ratio_read Z hw hm i j).mp h
  obtain ⟨_,_,_,H,_⟩ := id hm
  obtain ⟨m,n,s,l⟩ := (H _ _ g).2.2 _ _ t
  obtain ⟨mw,nw,_⟩ := ((H _ _ g).record s).1
  let U : N B := ⟨m,mw⟩
  let V : N B := ⟨n,nw⟩
  refine ⟨_,_,lift_bound Z hw hm b U V ⟨_,g,s⟩,(rat_cmp Z hw _ _ _ _).mpr ?_⟩
  rw [times_comm V p,← times_assoc,times_rotate U q j,times_assoc U j q]
  exact (rat_cmp Z hw _ _ U V).mp l

def RatioCut (r mu k a w : X) := (∀ p, p ∈ₘ r → ∃ i j, OP p i j) ∧
    ∀ i j, Get r i j ↔ RatioAt mu k a i j w

theorem ratioCutD {α : Type*} (r mu k a w : α) :
    D fun e : α → X => RatioCut (e r) (e mu) (e k) (e a) (e w) := by
  unfold RatioCut; apply D.conj; apply D.all; apply D.imp; apply D.atom
  apply D.ex; apply D.ex; apply D.OP; apply D.all; apply D.all; apply D.iff
  apply D.Get; apply ratioD

include Z hw hm in
theorem ratio_unit (ba : BorelSet a c w) (bk : BorelSet k c w) (ak : Sub a k)
    (h : RatioCut r mu k a w) : UnitCut r w := by
  refine ⟨?_,?_,?_⟩
  · intro p pr
    obtain ⟨i,j,e⟩ := h.1 p pr
    have t := (h.2 i j).mp ⟨p,e,pr⟩
    exact ⟨i,j,t.1,ratio_strict Z hw hm ba bk ak ⟨i,t.1.1⟩ ⟨j,t.1.2.1⟩ t,e⟩
  · intro i j m n l y t
    have g := (h.2 _ _).mp y
    exact (h.2 _ _).mpr (ratio_down Z hw hm ⟨i,l.1⟩ ⟨j,l.2.1⟩
      ⟨m,g.1.1⟩ ⟨n,g.1.2.1⟩ (as_pos Z hw l.2.2) (.inr ((rat_cmp Z hw _ _ _ _).mp t)) g)
  intro i j q
  have g := (h.2 _ _).mp q
  obtain ⟨u,v,p,lt⟩ := ratio_up Z hw hm ⟨i,g.1.1⟩ ⟨j,g.1.2.1⟩ g
  exact ⟨u,v,(h.2 _ _).mpr p,lt⟩

#print axioms ratio_unit
end IU892Transfer
