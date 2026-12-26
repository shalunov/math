import IU892OmitEdges
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000
noncomputable section
namespace IU892Transfer
open IU.SmallTests IU.SmallTests.DMeasure
open IU823FO (N)
universe u
variable {X : Type u} [L.Structure X] {w mu c k d a t i j x f r : X}
variable (Z : ZF X) (hw : Omega w) (hc : CantorSpace c w) (hm : Probability mu c w)
local notation "B" => native Z hw

include Z hm in
theorem lower_read (xk : x ∈ₘ k) (r' : Accum mu k w x r) (h : LowerCut a mu k w i j) :
    x ∈ₘ a ↔ ¬ Get r i j := by
  obtain ⟨b,u,g⟩ := r'
  rw [h x]
  refine ⟨fun t e => t.2 _ u ⟨r,g,e⟩,fun t => ⟨xk,?_⟩⟩
  rintro v l ⟨q,G,qij⟩
  obtain rfl := Z.ext fun y => (l y).trans (u y).symm
  obtain ⟨_,_,T,_⟩ := hm
  exact t (T.2.2 _ _ _ G g ▸ qij)

include hc hm in
theorem edge_free (ck : Closed k c w) (atom : NoPointMass mu k c w)
    (gd : GD d c w) (dk : Sub d k) (pd : ¬ NullBorel mu d c w) :
    ∃ h e, GD h c w ∧ DiffSet h d e ∧ NullBorel mu e c w ∧ ¬ NullBorel mu h c w ∧
      EdgeFree h mu k w ∧ ∀ x r, x ∈ₘ h → Accum mu k w x r → Get r (0 : N B).v (1 : N B).v := by
  obtain ⟨a,lo⟩ := lower_exists Z mu k w (0 : N B).v (1 : N B).v
  obtain ⟨F,hF,b,hit⟩ := edge_bank Z hw hc hm ck atom lo
  obtain ⟨e,he⟩ := Z.collect hF
  have ne := null_sequence Z hw hm hF (fun i t g => (b i t g).2.1) he
  obtain ⟨o,ho⟩ := Z.diff c e
  have cl := fun i t (g : Get F i t) => (b i t g).1
  have go : GD o c w := open_gap Z hw hF hF he he cl cl ho
    (fun x => ⟨fun q => ⟨q,((ho _).mp q).2⟩,And.left⟩)
  obtain ⟨h,dh⟩ := Z.diff d e
  have cap : Cap h d o := fun x => (dh x).trans
    (and_congr_right fun m => ((ho x).trans (and_iff_right (ck.1 _ (dk _ m)))).symm)
  have gh := GD.cap Z hw hc gd go cap
  refine ⟨h,e,gh,dh,ne,?_,?_,?_⟩
  · intro n
    obtain ⟨t,ht⟩ := Z.join h e
    apply pd
    refine null_sub Z hw hm (gd.borel Z hw hc) (null_join Z hw hm n ne ht)
      fun x hx => (ht x).mpr ?_
    by_cases p : x ∈ₘ e
    · exact .inr p
    exact .inl ((dh x).mpr ⟨hx,p⟩)
  · intro i j v x iw jw q xh xv
    obtain ⟨n,t,g,sub⟩ := hit i j v iw jw q
    by_contra hn
    exact ((dh x).mp xh).2 ((he _).mpr ⟨n,t,hF.domain g,g,sub x xv
      (fun y yv l => hn ⟨y,yv,l⟩)⟩)
  intro x r xh acc
  obtain ⟨xd,xe⟩ := (dh x).mp xh
  obtain ⟨t,g⟩ := hF.2.1 _ (0 : N B).ok
  by_contra neg
  exact xe ((he x).mpr ⟨_,t,(0 : N B).ok,g,(b _ _ g).2.2 _ ((lower_read Z hm (dk x xd) acc lo).mpr neg)⟩)

include Z hw hc hm in
theorem edge_local (ck : Closed k c w) (free : EdgeFree d mu k w)
    (iw : i ∈ₘ w) (jw : j ∈ₘ w) (h : LowerCut a mu k w i j) (xd : x ∈ₘ d) (xa : x ∈ₘ a) :
    ∃ s, Word s w ∧ Sub s x ∧ ∀ z, z ∈ₘ k → Sub s z → z ∈ₘ a := by
  obtain ⟨y,ya,xy⟩ := free _ _ _ _ iw jw h xd xa
  have xc := ck.1 _ ((h _).mp xa).1
  have yc := ck.1 _ ((h _).mp ya).1
  obtain ⟨s,_,ws,_,sx,ty,rel⟩ := xy.neighborhoods Z hw hc xc yc
  refine ⟨s,ws,sx,fun z zk sz => (h _).mpr ⟨zk,fun b init p => ?_⟩⟩
  obtain ⟨l,g⟩ := initial Z k w y
  have zc := ck.1 z zk
  have bl := init.mono Z hw hc ck.1 zc yc g (rel z y zc yc sz ty)
  exact ((h _).mp ya).2 l g (hm.mono Z hw (init.borel Z hw hc ck zc) (g.borel Z hw hc ck yc) bl p)

#print axioms edge_free
#print axioms edge_local
end IU892Transfer
