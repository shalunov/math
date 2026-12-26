import IU892RatioAdd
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

include Z in
theorem cut_ext (h : RatioCut r mu k a w) (g : RatioCut p mu k a w) : r = p := by
  apply Z.ext
  intro l
  constructor
  · intro lr
    obtain ⟨i,j,u⟩ := h.1 l lr
    obtain ⟨l',u',d⟩ := (g.2 i j).mpr ((h.2 i j).mp ⟨l,u,lr⟩)
    exact Z.uniqOp u' u ▸ d
  intro lp
  obtain ⟨i,j,u⟩ := g.1 l lp
  obtain ⟨l',u',d⟩ := (h.2 i j).mpr ((g.2 i j).mp ⟨l,u,lp⟩)
  exact Z.uniqOp u' u ▸ d

include Z in
theorem cut_exists (mu k a w : X) : ∃ r, RatioCut r mu k a w := by
  obtain ⟨d,g⟩ := Z.product w w
  obtain ⟨r,t,h⟩ := Z.relation g (fun v =>
    RatioAt (v (par mu)) (v (par k)) (v (par a)) (v fstV) (v sndV) (v (par w)))
    (by apply ratioD)
  refine ⟨r,fun p pr => ?_,fun i j =>
    (h _ _).trans ⟨fun x => x.2.2,fun y => ⟨y.1.1,y.1.2.1,y⟩⟩⟩
  obtain ⟨i,j,_,_,e⟩ := (g _).mp (t _ pr)
  exact ⟨i,j,e⟩

include Z in
theorem ratio_graph (s mu k w : X) :
    ∃ ν, Graph ν s ∧ ∀ a r, Get ν a r → ∀ b, Cap b a k → RatioCut r mu k b w := by
  obtain ⟨ν,h,r⟩ := build Z s (fun v => ∃ b,
    Cap b (v fstV) (v (par k)) ∧ RatioCut (v sndV) (v (par mu)) (v (par k)) b (v (par w)))
    (by apply D.ex; apply D.conj; apply capD; apply ratioCutD)
    (by intro a _
        obtain ⟨b,v⟩ := cap_exists Z a k
        obtain ⟨r,q⟩ := cut_exists Z mu k b w
        refine ⟨r,⟨b,v,q⟩,?_⟩
        rintro r' ⟨b',v',q'⟩
        obtain rfl := Z.ext fun x => (v' x).trans (v x).symm
        exact cut_ext Z q' q)
  refine ⟨ν,h,?_⟩
  intro a p e b v
  obtain ⟨b',v',u⟩ := r a p e
  obtain rfl := Z.ext fun x => (v' x).trans (v x).symm
  exact u

include Z in
theorem cap_sequence (hf : Graph F w) (inc : Increasing F) (su : SeqUnion a F w)
    (h : Cap b a k) :
    ∃ G, Graph G w ∧ Increasing G ∧ SeqUnion b G w ∧
      ∀ i r, Get G i r → ∃ v, Get F i v ∧ Cap r v k := by
  obtain ⟨G,hg,g⟩ := build Z w (fun e =>
    ∃ v, Get (e (par F)) (e fstV) v ∧ Cap (e sndV) v (e (par k)))
    (by apply D.ex; apply D.conj; apply D.Get; apply capD)
    (by intro i iw
        obtain ⟨v,e⟩ := hf.2.1 _ iw
        obtain ⟨r,u⟩ := cap_exists Z v k
        refine ⟨r,⟨v,e,u⟩,?_⟩
        rintro r' ⟨v',e',u'⟩
        obtain rfl := hf.2.2 _ _ _ e' e
        exact Z.ext fun x => (u' x).trans (u x).symm)
  change ∀ i r, Get G i r → ∃ v, Get F i v ∧ Cap r v k at g
  refine ⟨G,hg,?_,?_,g⟩
  · intro i j r t ij u p x xr
    obtain ⟨v,e,c⟩ := g _ _ u
    obtain ⟨l,y,b⟩ := g _ _ p
    obtain ⟨xv,xk⟩ := (c _).mp xr
    exact (b _).mpr ⟨inc _ _ _ _ ij e y x xv,xk⟩
  intro x; rw [h x,su x]
  constructor
  · rintro ⟨⟨i,l,iw,u,xl⟩,xk⟩
    obtain ⟨r,e⟩ := hg.2.1 i iw
    obtain ⟨l',u',d⟩ := g _ _ e
    exact ⟨i,r,iw,e,(d _).mpr ⟨hf.2.2 _ _ _ u u' ▸ xl,xk⟩⟩
  rintro ⟨i,r,iw,e,xr⟩
  obtain ⟨l,u,d⟩ := g _ _ e
  exact ⟨⟨i,l,iw,u,((d _).mp xr).1⟩,((d _).mp xr).2⟩

#print axioms ratio_graph
#print axioms cap_sequence
end IU892Transfer
