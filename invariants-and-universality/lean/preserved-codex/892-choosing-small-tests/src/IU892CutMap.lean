import IU892Cumulative
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 950000
noncomputable section
namespace IU892Transfer
open IU.SmallTests IU.SmallTests.DMeasure
universe u
variable {X : Type u} [L.Structure X] {w c d f mu r a b e v k x y z s H : X}
variable (Z : ZF X) (hw : Omega w) (hc : CantorSpace c w) (hm : Probability mu c w)

def Cuts (H w : X) := ∀ u, u ∈ₘ H ↔ UnitCut u w

theorem cuts (Z : ZF X) (w : X) : ∃ H, Cuts H w := by
  obtain ⟨p,hp⟩ := Z.product w w
  obtain ⟨q,hq⟩ := Z.power p
  obtain ⟨H,hH⟩ := Z.cut q (fun v => UnitCut (v arg) (v (param w))) (by apply D.UnitCut)
  refine ⟨H,fun u => (hH u).trans ⟨And.right,fun h => ⟨(hq _).mpr ?_,h⟩⟩⟩
  intro t ht
  obtain ⟨i,j,⟨iw,jw,_⟩,_,op⟩ := h.1 _ ht
  exact hp.get iw jw op

include Z hw hc hm in
theorem cumulative_graph (ck : Closed k c w) (hs : Sub d c) (Hc : Cuts H w) :
    ∃ f, MapTo f d H ∧ ∀ x u, Get f x u → Accum mu k w x u := by
  obtain ⟨s,g,G,h,_⟩ := hm
  refine Z.makeMap d H (fun v => Accum (v (par mu)) (v (par k)) (v (par w)) (v fstV) (v sndV))
    (by apply accumD) ?_
  intro x hx
  obtain ⟨a,r⟩ := initial Z k w x
  obtain ⟨t,m⟩ := G.2.1 _ ((g a).mpr (r.borel Z hw hc ck (hs x hx)))
  refine ⟨t,⟨(Hc t).mpr (h _ _ m),a,r,m⟩,?_⟩
  rintro t' ⟨_,a',r',m'⟩
  change Initial a' k w x at r'
  obtain rfl := Z.ext fun y => (r' y).trans (r y).symm
  exact G.2.2 _ _ _ m' m

def StrictCuts (f d w : X) :=
  ∀ x y u v, x ∈ₘ d → Get f x u → Get f y v → Before w x y →
    Sub u v ∧ ∃ i j, Get v i j ∧ ¬ Get u i j

include Z hw hc hm in
theorem cut_map (ad : AD w) (ck : Closed k c w) (pos : ¬ NullBorel mu k c w)
    (atom : NoPointMass mu k c w) :
    ∃ d e H f, GD d c w ∧ DiffSet d k e ∧ NullBorel mu e c w ∧ ¬ NullBorel mu d c w ∧
      Cuts H w ∧ MapTo f k H ∧ (∀ x u, Get f x u → Accum mu k w x u) ∧
      StrictCuts f d w ∧ ∀ x y u, x ∈ₘ d → y ∈ₘ d → Get f x u → Get f y u → x = y := by
  obtain ⟨d,r,e,gd,dd,ne,sup,dense⟩ := conull_order Z hw hc hm ad ck atom
  obtain ⟨H,hH⟩ := cuts Z w
  obtain ⟨f,hf,g⟩ := cumulative_graph Z hw hc hm ck ck.1 hH
  have strict : StrictCuts f d w := fun _ _ _ _ xd gx gy xy =>
    accum_strict Z hw hc hm ck sup dense xd (ck.1 _ (hf.1.domain gy)) (g _ _ gx) (g _ _ gy) xy
  refine ⟨d,e,H,f,gd,dd,ne,?_,hH,hf,g,strict,?_⟩
  · intro nd
    obtain ⟨t,ht⟩ := Z.join d e
    apply pos
    refine null_sub Z hw hm (closed_borel Z hw hc ck) (null_join Z hw hm nd ne ht)
      fun x hx => (ht x).mpr ?_
    by_cases h : x ∈ₘ e
    · exact .inr h
    · exact .inl ((dd x).mpr ⟨hx,h⟩)
  · intro x y u xd yd gx gy
    rcases before_cases Z hw hc (ck.1 _ (hf.1.domain gx)) (ck.1 _ (hf.1.domain gy)) with xy|xy|yx
    · obtain ⟨_,_,p,n⟩ := (strict x y u u xd gx gy xy).2
      exact (n p).elim
    · exact xy
    · obtain ⟨_,_,p,n⟩ := (strict y x u u yd gy gx yx).2
      exact (n p).elim

#check cut_map
#print axioms cut_map
end IU892Transfer
