import IU892FiniteFold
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

def Estimate (mu a b d c w n : X) := BorelSet a c w ∧ ∃ p q t r,
  Ceiling mu a d p w ∧ q ∈ₘ w ∧ CardAs q b ∧ (p = q ∨ p ∈ₘ q) ∧
  t ∈ₘ w ∧ r ∈ₘ w ∧ SumNat t n n ∧ SumNat r p t ∧ (q = r ∨ q ∈ₘ r)

theorem estimateD {α : Type*} (mu a b d c w n : α) :
    D fun e : α → X => Estimate (e mu) (e a) (e b) (e d) (e c) (e w) (e n) := by
  unfold Estimate
  apply D.conj; apply D.BorelSet; apply D.ex; apply D.ex; apply D.ex; apply D.ex
  apply D.conj; apply ceilingD; apply D.conj; apply D.atom; apply D.conj; apply D.CardAs
  apply D.conj; apply D.disj; apply D.eq; apply D.atom; apply D.conj; apply D.atom
  apply D.conj; apply D.atom; apply D.conj; apply D.SumNat; apply D.conj; apply D.SumNat
  apply D.disj; apply D.eq; apply D.atom

theorem estimate_intro (p q n : N B) (ha : BorelSet a c w)
    (e : Ceiling mu a d p.v w) (h : CardAs q.v b)
    (pq : p ≤ q) (qr : q ≤ plus p (plus n n)) : Estimate mu a b d c w n.v :=
  ⟨ha,_,_,_,_,e,q.ok,h,pq.imp_left (congrArg IU823FO.N.v),(plus n n).ok,(plus p (plus n n)).ok,sum_write Z hw n n,
    sum_write Z hw p (plus n n),qr.imp_left (congrArg IU823FO.N.v)⟩

theorem estimate_read {n : N B} (e : Estimate mu a b d c w n.v) :
    ∃ p q : N B, Ceiling mu a d p.v w ∧ CardAs q.v b ∧ p ≤ q ∧ q ≤ plus p (plus n n) := by
  obtain ⟨_,p,q,t,r,h,u,v,l,tw,rw,s,g,b⟩ := e
  let P : N B := ⟨p,h.1⟩
  let T' : N B := ⟨t,tw⟩
  let R' : N B := ⟨r,rw⟩
  refine ⟨P,⟨q,u⟩,h,v,l.imp_left IU823FO.N.ext,?_⟩
  rw [← sum_read Z hw T' n n s,← sum_read Z hw R' P T' g]
  exact b.imp_left IU823FO.N.ext

include hm in
theorem estimate_step {d n : N B} (d0 : 0 < d)
    (ea : Estimate mu a b d.v c w n.v) (bx : BorelSet x c w)
    (p : N B) (q : Ceiling mu x d.v p.v w) (k : CardAs p.v y)
    (ds : DisjointIn a x) (ja : JoinSet U a x) (dt : DisjointIn b y) (jb : JoinSet V b y) :
    Estimate mu U V d.v c w (S n).v := by
  obtain ⟨l,m,h,g,u,r⟩ := estimate_read Z hw ea
  obtain ⟨v,hv⟩ := ceiling_exists Z hw hm d.ok U
  let t : N B := ⟨v,hv.1⟩
  have cmp := mesh_add Z hw hm ea.1 bx ds ja d0 h q (t:=t) hv
  refine estimate_intro Z hw t (plus m p) (S n) (BorelSet.join ja ea.1 bx) hv
    (cards_add Z hw m p g k dt jb) (IU823FO.ll cmp.1 (IU823FO.monoL _ u)) ?_
  have l1 := IU823FO.monoL p r
  rw [IU821FO.add_assoc,IU823FO.comm (plus n n),← IU821FO.add_assoc] at l1
  apply IU823FO.ll l1
  have l2 := IU823FO.monoL (plus n n) cmp.2
  rw [IU823FO.sp,IU823FO.sp] at l2
  rw [IU823FO.sp n,IU823FO.ps,IU823FO.ps,IU823FO.ps]
  exact l2

#print axioms estimate_step
end IU892Transfer
