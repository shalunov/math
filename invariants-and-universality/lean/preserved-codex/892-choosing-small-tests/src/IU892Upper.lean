import IU892LastPoint
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 650000
noncomputable section
namespace IU892Transfer
open IU.SmallTests IU.SmallTests.DMeasure
universe u
variable {X : Type u} [L.Structure X] {w c d f mu r a b e k x y z s H i j n : X}
variable (Z : ZF X) (hw : Omega w) (hc : CantorSpace c w) (hm : Probability mu c w)

include Z hw hc hm in
theorem LowerCut.upper (ck : Closed k c w) (atom : NoPointMass mu k c w)
    (h : LowerCut a mu k w i j) : ¬ PositiveAt mu a i j := by
  have ca := h.closed Z hw hc hm ck
  by_cases ne : ∃ x, x ∈ₘ a
  · obtain ⟨x,xa,last⟩ := greatest Z hw hc ca ne
    obtain ⟨xk,q⟩ := (h _).mp xa
    obtain ⟨u,hu⟩ := initial Z k w x
    obtain ⟨s,hs⟩ := Z.sing x
    have ns := atom x s xk hs
    obtain ⟨v,hv⟩ := Z.join u s
    have xu : ¬ x ∈ₘ u := fun t => Before.irrefl Z hw hc (ck.1 _ xk) (((hu _).mp t).2)
    have dv : DiffSet s v u := by
      intro y
      rw [hv y,hs y]
      exact ⟨fun e => ⟨.inr e,e.symm ▸ xu⟩,fun t => t.1.resolve_left t.2⟩
    have ub := hu.borel Z hw hc ck (ck.1 _ xk)
    have vb := BorelSet.join hv ub ns.1
    have sub : Sub a v := by
      intro y ya
      refine (hv _).mpr ?_
      rcases before_cases Z hw hc (ca.1 _ ya) (ca.1 _ xa) with yx|yx|xy
      · exact .inl ((hu y).mpr ⟨((h y).mp ya).1,yx⟩)
      · exact .inr ((hs y).mpr yx)
      · exact (last _ ya xy).elim
    obtain ⟨m,gu,gv⟩ := matching_of_null_gap Z hw hm ub vb
      (fun y t => (hv _).mpr (.inl t)) dv ns
    intro pos
    obtain ⟨r,g,p⟩ := hm.mono Z hw (closed_borel Z hw hc ca) vb sub pos
    obtain ⟨_,_,F,_⟩ := hm
    exact q _ hu ⟨m,gu,F.2.2 _ _ _ g gv ▸ p⟩
  have ea : EmptySet a := fun x t => ne ⟨x,t⟩
  exact null_avoid hm (empty_closed_null Z hw hc hm ea).2

include Z hw hc hm in
theorem cut_distribution (ad : AD w) (ck : Closed k c w) (pos : ¬ NullBorel mu k c w)
    (atom : NoPointMass mu k c w) :
    ∃ d e H f, GD d c w ∧ DiffSet d k e ∧ NullBorel mu e c w ∧ ¬ NullBorel mu d c w ∧
      Cuts H w ∧ MapTo f k H ∧ (∀ x u, Get f x u → Accum mu k w x u) ∧
      StrictCuts f d w ∧ (∀ x y u, x ∈ₘ d → y ∈ₘ d → Get f x u → Get f y u → x = y) ∧
      ∀ i j, ∃ a, Closed a c w ∧ Sub a k ∧ ¬ PositiveAt mu a i j ∧
        ∀ x u, Get f x u → (x ∈ₘ a ↔ ¬ Get u i j) := by
  obtain ⟨d,e,H,f,gd,dd,ne,pd,cut,F,acc,str,inj⟩ := cut_map Z hw hc hm ad ck pos atom
  refine ⟨d,e,H,f,gd,dd,ne,pd,cut,F,acc,str,inj,fun i j => ?_⟩
  obtain ⟨a,h⟩ := lower_exists Z mu k w i j
  refine ⟨a,h.closed Z hw hc hm ck,fun _ t => ((h _).mp t).1,h.upper Z hw hc hm ck atom,
    fun x u g => ?_⟩
  obtain ⟨b,r,m⟩ := acc x u g
  rw [h x]
  refine ⟨fun t p => t.2 _ r ⟨u,m,p⟩,fun t => ⟨F.1.domain g,?_⟩⟩
  rintro v l ⟨q,G,qij⟩
  obtain rfl := Z.ext fun y => (l y).trans (r y).symm
  obtain ⟨_,_,T,_⟩ := hm
  exact t (T.2.2 _ _ _ G m ▸ qij)

#check cut_distribution
#print axioms cut_distribution
end IU892Transfer
