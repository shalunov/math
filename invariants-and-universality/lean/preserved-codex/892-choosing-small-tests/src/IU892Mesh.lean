import IU892FractionTail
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

/-- The least numerator of an upper bound on the fixed internal grid. -/
def Ceiling (mu a n p w : X) := p ∈ₘ w ∧ (¬ PositiveAt mu a p n) ∧
  ∀ i, i ∈ₘ p → PositiveAt mu a i n

theorem ceilingD {α : Type*} (mu a n p w : α) :
    D fun e : α → X => Ceiling (e mu) (e a) (e n) (e p) (e w) := by
  unfold Ceiling
  apply D.conj; apply D.atom; apply D.conj; apply D.neg; apply D.PositiveAt
  apply D.all; apply D.imp; apply D.atom; apply D.PositiveAt

include Z hw hm in
theorem ceiling_exists (nw : n ∈ₘ w) (a : X) : ∃ p, Ceiling mu a n p w := by
  obtain ⟨h,m⟩ := Z.cut w (fun e => ¬ PositiveAt (e (param mu)) (e (param a))
    (e arg) (e (param n))) (by apply D.neg; apply D.PositiveAt)
  have hn : n ∈ₘ h := by
    apply (m n).mpr
    refine ⟨nw,?_⟩
    rintro ⟨r,g,p⟩
    obtain ⟨_,_,_,C,_⟩ := hm
    exact Z.irrefl n ((C _ _ g).record p).2
  obtain ⟨p,hp,low⟩ := Z.foundation h ⟨n,hn⟩
  have v := (m _).mp hp
  exact ⟨p,v.1,v.2,fun i e => Classical.byContradiction fun ne =>
    low _ e ((m i).mpr ⟨hw.closed Z v.1 _ e,ne⟩)⟩

theorem Ceiling.bound {p q l : N B} (h : Ceiling mu a l.v p.v w)
    (e : ¬ PositiveAt mu a q.v l.v) : p ≤ q :=
  (IU823FO.total _ _).resolve_right fun s => e (h.2.2 _ s)

include hm in
theorem Ceiling.le {p l : N B} (h : Ceiling mu a l.v p.v w) : p ≤ l := by
  apply Ceiling.bound Z hw h
  rintro ⟨r,g,t⟩
  obtain ⟨_,_,_,C,_⟩ := hm
  exact Z.irrefl _ ((C _ _ g).record t).2

include hm in
theorem mesh_add (ha : BorelSet a c w) (hb : BorelSet b c w)
    (dis : DisjointIn a b) (hv : JoinSet v a b) {p q t l : N B} (l0 : 0 < l)
    (a1 : Ceiling mu a l.v p.v w) (b1 : Ceiling mu b l.v q.v w)
    (v1 : Ceiling mu v l.v t.v w) :
    t ≤ plus p q ∧ plus p q ≤ S (S t) := by
  refine ⟨Ceiling.bound Z hw v1 (sum_bound Z hw hm ha hb dis hv p q l a1.2.1 b1.2.1),?_⟩
  have vb := BorelSet.join hv ha hb
  have va : p ≤ t := Ceiling.bound Z hw a1 fun r => v1.2.1 (hm.mono Z hw ha vb
    (fun x e => (hv x).mpr (.inl e)) r)
  have vc : q ≤ t := Ceiling.bound Z hw b1 fun r => v1.2.1 (hm.mono Z hw hb vb
    (fun x e => (hv x).mpr (.inr e)) r)
  have st : t ≤ S (S t) := .inr (IU823FO.trans (IU823FO.next _) (IU823FO.next _))
  rcases IU823FO.casesN p with rfl|⟨i,rfl⟩
  · rw [IU823FO.zp]; exact IU823FO.ll vc st
  rcases IU823FO.casesN q with rfl|⟨j,rfl⟩
  · rw [IU823FO.p0]; exact IU823FO.ll va st
  rw [IU823FO.sp,IU823FO.ps]
  apply IU823FO.monoS; apply IU823FO.monoS
  refine (IU823FO.total _ _).resolve_right fun s => v1.2.1 ?_
  exact sum_above Z hw hm ha hb dis hv t l i j l l0 l0 (.inr (a1.2.2 _ (IU823FO.next i)))
    (b1.2.2 _ (IU823FO.next j)) (times_lt l0 s)

#print axioms mesh_add
end IU892Transfer
