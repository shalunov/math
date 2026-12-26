import IU892CutMap
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000
noncomputable section
namespace IU892Transfer
open IU.SmallTests IU.SmallTests.DMeasure
universe u
variable {X : Type u} [L.Structure X] {w c d f mu r a b e v k x y z s H i j n : X}
variable (Z : ZF X) (hw : Omega w) (hc : CantorSpace c w) (hm : Probability mu c w)

include Z hw hc in
theorem outside_prefix (xn : x ∈ₘ c) (zn : z ∈ₘ c)
    (nw : n ∈ₘ w) (yx : Before w y x) (ne : ¬ AgreeBefore y x n)
    (xz : AgreeBefore x z n) : Before w y z := by
  obtain ⟨i,p,q,hi,ag,t,u,l⟩ := yx
  have h : i ∈ₘ n := by
    rcases hw.trichotomy Z hi nw with h|rfl|h
    · exact h
    · exact (ne ag).elim
    · exact (ne (BM.ag_le ag (hw.transitive Z hi n h))).elim
  obtain ⟨r,v⟩ := (script Z hw hc zn).total hi
  obtain rfl := xz i h _ _ u v
  exact ⟨i,p,q,hi,BM.ag_trans Z hw (script Z hw hc xn) hi ag
    (BM.ag_le xz (hw.transitive Z nw i h)),t,v,l⟩

include Z hw hc hm in
theorem cut_local (ck : Closed k c w) (xc : x ∈ₘ c) (h : Initial a k w x)
    (q : PositiveAt mu a i j) :
    ∃ s, Word s w ∧ Sub s x ∧ ∀ z b, z ∈ₘ c → Sub s z → Initial b k w z → PositiveAt mu b i j := by
  obtain ⟨o,ho⟩ := initial Z c w x
  have op : OpenIn o c w := by
    refine ⟨fun y t => ((ho y).mp t).1,fun y t => ?_⟩
    obtain ⟨yc,yx⟩ := (ho y).mp t
    obtain ⟨s,_,hs,_,sy,tx,t⟩ := yx.neighborhoods Z hw hc yc xc
    exact ⟨s,hs,sy,fun z zc sz => (ho z).mpr ⟨zc,t z x zc xc sz tx⟩⟩
  have ao : Sub a o := fun y t => (ho y).mpr ((h y).mp t |>.imp_left (ck.1 _))
  have ab := h.borel Z hw hc ck xc
  obtain ⟨n,u,v,nw,core,cap,pv⟩ := retain_inside_open Z hw hc hm ab op ao q
  obtain ⟨B,hB,g⟩ := id hc
  obtain ⟨s,hs,sx⟩ := BM.restrict_script Z ((g x).mp xc) (hw.closed Z nw)
  have borel := cap.borel Z ab ((core.level Z g).borel Z hw hB g nw)
  refine ⟨s,⟨_,_,hB,nw,hs⟩,sx,fun z b zc sz bh =>
    hm.mono Z hw borel (bh.borel Z hw hc ck zc) ?_ pv⟩
  intro y yv
  obtain ⟨ya,yu⟩ := (cap y).mp yv
  obtain ⟨yk,yx⟩ := (h y).mp ya
  have yc := ck.1 y yk
  have ne : ¬ AgreeBefore y x n := by
    intro ag
    have sy := BM.sub_of_ag Z hs.1 (script Z hw hc yc) (hw.closed Z nw) sx (BM.ag_symm ag)
    have xu := (core.level Z g).2 s hs y x yu xc sy sx
    exact Before.irrefl Z hw hc xc (((ho x).mp (core.sub _ xu)).2)
  exact (bh y).mpr ⟨yk,outside_prefix Z hw hc xc zc nw yx ne
    (BM.prefix_ag hs.1 (script Z hw hc xc) (script Z hw hc zc) sx sz)⟩

def LowerCut (a mu k w i j : X) :=
  ∀ x, x ∈ₘ a ↔ x ∈ₘ k ∧ ∀ b, Initial b k w x → ¬ PositiveAt mu b i j

theorem lowerCutD {α : Type*} (a mu k w i j : α) :
    D fun v : α → X => LowerCut (v a) (v mu) (v k) (v w) (v i) (v j) := by
  unfold LowerCut
  apply D.all; apply D.iff; apply D.atom; apply D.conj; apply D.atom
  apply D.all; apply D.imp; apply initialD; apply D.neg; apply D.PositiveAt

theorem lower_exists (Z : ZF X) (mu k w i j : X) : ∃ a, LowerCut a mu k w i j :=
  Z.cut k (fun v => ∀ b, Initial b (v (param k)) (v (param w)) (v arg) →
    ¬ PositiveAt (v (param mu)) b (v (param i)) (v (param j)))
    (by apply D.all; apply D.imp; apply initialD; apply D.neg; apply D.PositiveAt)

include Z hw hc hm in
theorem LowerCut.closed (ck : Closed k c w) (h : LowerCut a mu k w i j) : Closed a c w := by
  obtain ⟨o,ho⟩ := Z.diff c a
  refine ⟨fun x t => ck.1 _ ((h x).mp t).1,o,ho,fun x t => ((ho x).mp t).1,fun x t => ?_⟩
  obtain ⟨xc,xa⟩ := (ho _).mp t
  by_cases xk : x ∈ₘ k
  · obtain ⟨b,r⟩ := initial Z k w x
    have p : PositiveAt mu b i j := by
      by_contra n
      apply xa
      refine (h x).mpr ⟨xk,fun v g => ?_⟩
      obtain rfl := Z.ext fun m => (g m).trans (r m).symm
      exact n
    obtain ⟨s,hs,sx,all⟩ := cut_local Z hw hc hm ck xc r p
    refine ⟨s,hs,sx,fun y yc sy => (ho y).mpr ⟨yc,fun u => ?_⟩⟩
    obtain ⟨v,g⟩ := initial Z k w y
    exact ((h _).mp u).2 v g (all _ _ yc sy g)
  obtain ⟨_,l,dl,op⟩ := ck
  obtain ⟨s,hs,sx,all⟩ := op.2 x ((dl _).mpr ⟨xc,xk⟩)
  exact ⟨s,hs,sx,fun y yc sy => (ho y).mpr ⟨yc,fun u =>
    ((dl _).mp (all y yc sy)).2 ((h _).mp u).1⟩⟩

#print axioms LowerCut.closed
end IU892Transfer
