import IU892RatioFull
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

def SumRead (P Q : N B → N B → Prop) (i j : N B) :=
  ∃ m n d : N B, 0 < d ∧ (m = 0 ∨ P m d) ∧ (n = 0 ∨ Q n d) ∧
    times i d < times (plus m n) j

theorem sum_iff (i j : N B) : BelowSum i.v j.v a b w ↔
    SumRead Z hw (fun x y => Get a x.v y.v) (fun x y => Get b x.v y.v) i j := by
  constructor
  · rintro ⟨l,m,n,k,⟨mw,lw,hl⟩,nw,kw,ma,nb,q,t⟩
    let L : N B := ⟨l,lw⟩
    let M : N B := ⟨m,mw⟩
    let T : N B := ⟨n,nw⟩
    let K : N B := ⟨k,kw⟩
    have lt := (rat_cmp Z hw i j K L).mp t
    rw [sum_read Z hw K M T q] at lt
    exact ⟨M,T,L,as_pos Z hw hl,ma.imp_left (fun e => N.ext (Z.uniqEmpty e (zero_empty Z hw))),
      nb.imp_left (fun e => N.ext (Z.uniqEmpty e (zero_empty Z hw))),lt⟩
  rintro ⟨m,n,d,h,ma,nb,l⟩
  exact ⟨_,_,_,_,rat Z hw m d h,n.ok,(plus m n).ok,
    ma.imp_left (fun (e : m = 0) => e.symm ▸ zero_empty Z hw),
    nb.imp_left (fun (e : n = 0) => e.symm ▸ zero_empty Z hw),
    sum_write Z hw m n,(rat_cmp Z hw _ _ _ _).mpr l⟩

include hm in
theorem pos_read (g : Get mu a r) {i j : X} : PositiveAt mu a i j ↔ Get r i j := by
  obtain ⟨_,_,h,_⟩ := hm
  exact ⟨fun ⟨_,e,t⟩ => h.2.2 _ _ _ e g ▸ t,fun t => ⟨_,g,t⟩⟩

include hm in
theorem added_iff (ba : BorelSet a c w) (bb : BorelSet b c w)
    (dis : DisjointIn a b) (jv : JoinSet v a b) (i j : N B) (j0 : 0 < j) :
    PositiveAt mu v i.v j.v ↔ SumRead Z hw
      (fun x y => PositiveAt mu a x.v y.v) (fun x y => PositiveAt mu b x.v y.v) i j := by
  obtain ⟨s,hs,h,_,_,_,add,_⟩ := id hm
  obtain ⟨r,gr⟩ := h.2.1 _ ((hs _).mpr ba)
  obtain ⟨t,gt⟩ := h.2.1 _ ((hs _).mpr bb)
  obtain ⟨u,gu⟩ := h.2.1 _ ((hs _).mpr (BorelSet.join jv ba bb))
  rw [pos_read hm gu,add _ _ _ _ _ _ gr gt dis jv gu _ _ (rat Z hw i j j0),sum_iff Z hw]
  simp only [SumRead,pos_read hm gr,pos_read hm gt]

#print axioms added_iff
end IU892Transfer
