import IU892RatioGraph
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

/-- The normalized restriction is a graph of lower cuts on the very
same internal Borel sigma algebra. -/
def Normalized (ν mu k c w : X) := Probability ν c w ∧
  ∀ a b, BorelSet a c w → Cap b a k → ∀ i j, PositiveAt ν a i j ↔ RatioAt mu k b i j w

include Z hw hm in
theorem normalize_exists (bk : BorelSet k c w) (nk : ¬ NullBorel mu k c w) :
    ∃ ν, Normalized ν mu k c w := by
  obtain ⟨s,hs,_,_,_,_,_,cont⟩ := id hm
  obtain ⟨ν,h,g⟩ := ratio_graph Z s mu k w
  have map (a r : X) (e : Get ν a r) : BorelSet a c w := (hs a).mp (h.domain e)
  have rd (a b : X) (ba : BorelSet a c w) (k' : Cap b a k) (i j : X) :
      PositiveAt ν a i j ↔ RatioAt mu k b i j w := by
    obtain ⟨r,e⟩ := h.2.1 a ((hs a).mpr ba)
    refine Iff.trans ?_ ((g a r e b k').2 i j)
    exact ⟨fun ⟨_,u,t⟩ => h.2.2 _ _ _ u e ▸ t,fun t => ⟨_,e,t⟩⟩
  have bo : BorelSet c c w := (hs _).mp hs.sigma.1.2.1
  refine ⟨ν,⟨s,hs,h,?_,?_,?_,?_,?_⟩,rd⟩
  · intro a r e
    obtain ⟨b,t⟩ := cap_exists Z a k
    exact ratio_unit Z hw hm (t.borel Z (map _ _ e) bk) bk (fun _ i => ((t _).mp i).2) (g _ _ e _ t)
  · intro a r ea e p pr
    have t : Cap a a k := fun x => ⟨fun l => (ea _ l).elim,And.left⟩
    have q := g _ _ e _ t
    obtain ⟨i,j,u⟩ := q.1 p pr
    obtain ⟨_,_,_,_,_,_,_,_,_,_,l⟩ := (q.2 _ _).mp ⟨p,u,pr⟩
    obtain ⟨_,_,_,_,empty,_⟩ := hm
    obtain ⟨_,e₁,_,_,e₂⟩ := l
    exact empty _ _ ea e₁ _ e₂
  · intro i j ij lt
    have ct : Cap k c k := fun x => ⟨fun xk => ⟨bk.1 _ xk,xk⟩,And.right⟩
    exact (rd c k bo ct i j).mpr (ratio_full Z hw hm bk nk ⟨i,ij.1⟩ ⟨j,ij.2.1⟩ lt)
  · intro a b v r p q x y d j u
    obtain ⟨A,ac⟩ := cap_exists Z a k
    obtain ⟨B',bc⟩ := cap_exists Z b k
    obtain ⟨V,vc⟩ := cap_exists Z v k
    refine ratio_addcuts Z hw hm (ac.borel Z (map _ _ x) bk) (bc.borel Z (map _ _ y) bk)
      (fun z e f => d z ((ac _).mp e).1 ((bc _).mp f).1) ?_
      (g _ _ x _ ac) (g _ _ y _ bc) (g _ _ u _ vc)
    intro z
    rw [vc z,j z,ac z,bc z,or_and_right]
  intro F a i j y inc su _
  have eb (l r : X) (e : Get F l r) := (hs r).mp (y.range e)
  have ba := BorelSet.seq su y.1 eb
  obtain ⟨b,bc⟩ := cap_exists Z a k
  obtain ⟨G,hG,mon,un,r⟩ := cap_sequence Z y.1 inc su bc
  have ng : MapTo G w s := by
    refine ⟨hG,?_⟩
    intro l x e
    obtain ⟨v,u,h⟩ := r _ _ e
    exact (hs _).mpr (h.borel Z (eb _ _ u) bk)
  rw [rd a b ba bc]
  constructor
  · rintro ⟨t,p,q,m,n,w',l,v,d,o,u⟩
    obtain ⟨j,x,e,h⟩ := (cont G b _ _ ng mon un (u.ratCode hm)).mp u
    obtain ⟨z,f,k⟩ := r _ _ e
    exact ⟨_,_,f,(rd _ _ (eb _ _ f) k _ _).mpr ⟨t,p,q,m,n,w',l,v,d,o,h⟩⟩
  rintro ⟨j,x,f,px⟩
  obtain ⟨v,e⟩ := hG.2.1 j (y.1.domain f)
  obtain ⟨z,h,q⟩ := r _ _ e
  obtain rfl := y.single h f
  obtain ⟨t,p,l,m,n,w',u,a',d,o,s'⟩ := (rd _ _ (eb _ _ f) q _ _).mp px
  exact ⟨t,p,l,m,n,w',u,a',d,o,(cont G b _ _ ng mon un (s'.ratCode hm)).mpr ⟨_,_,e,s'⟩⟩

#print axioms normalize_exists
end IU892Transfer
