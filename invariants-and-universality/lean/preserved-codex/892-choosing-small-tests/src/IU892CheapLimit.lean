import IU892CheapBanks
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

variable (ad : AD w)
include hc hm ad in
theorem cheap_limit {P : X} {d : N B} (d0 : 0 < d) (hp : Prefix P m c w)
    (sm : Succ m n) (last : Get P n mu) (hR : BankAt R w) (hH : PowerOf H n c)
    (p : CheapBank R V mu n c w d.v H) (lim : Limiting P m R c w) : Limiting P n V c w := by
  obtain ⟨D',l,y⟩ := measure_fraction_tail Z hw ad hc hm hp sm last lim
  obtain ⟨a,z⟩ := Z.cut H (fun v => LimitAt (v (param V)) (v arg) (v (param w))) (by apply D.LimitAt)
  have nw := hw.closed Z hp.1 n (BM.succ_hit sm)
  refine ⟨a,large_mono Z hw nw l ?_,fun x xg =>
    (z x).trans ⟨And.right,fun r => ⟨(hH x).mpr xg,r⟩⟩⟩
  intro x xg xd
  refine (z x).mpr ⟨(hH x).mpr xg,?_⟩
  intro j i k jw r u
  let q : N B := ⟨k,r.2.1⟩
  let i' : N B := ⟨i,r.1⟩
  let v := tri3 (times q (plus d d))
  have l0 := IU823FO.ltS.mpr (IU823FO.zle v)
  obtain ⟨t,b,tw,bb,bd,g⟩ := y x xg xd j v.v (S v).v (S v).v jw
    (rat Z hw _ _ l0) (IU823FO.next v) (S v).ok
  refine ⟨t,tw,?_⟩
  intro i iw ti
  obtain ⟨Y,a⟩ := bank_slot (cheap_valid Z hR p) jw iw
  obtain ⟨s,h,ℓ,gs,gt,ev⟩ := cheap_read hR p a
  obtain ⟨ℓ',lw,lp,gl⟩ := hR.2.2 _ _ _ h
  obtain rfl := gl.dom_eq Z gs
  refine ⟨Y,a,above_cheap Z hw hc hm ad (m:=⟨ℓ',lw⟩) (p:=i') (q:=q) (n:=n)
    d0 u (as_pos Z hw lp) bb bd gs gt ?_ ?_⟩
  · intro j E je cheap
    obtain ⟨b,bj⟩ := gt.2.1 _ (gs.domain je)
    exact ⟨b,bj,(ev _ _ _ je bj x).mpr ⟨(hH _).mpr xg,cheap⟩⟩
  intro y yc yb
  obtain ⟨r,c',q⟩ := g y yc yb
  obtain ⟨s',e,a'⟩ := q i iw ti
  obtain rfl := bank_value hR e h
  exact ⟨r,c',a'⟩

#check cheap_limit
#print axioms cheap_limit
end IU892Transfer
