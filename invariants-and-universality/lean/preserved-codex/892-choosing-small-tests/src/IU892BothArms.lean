import IU892TailCoverage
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

include Z in
theorem output_unique (ht : MapTo t D' c) (p : HasBoth t x y a) (q : HasBoth t x y b) :
    a = b := by
  obtain ⟨u,r,l⟩ := p
  obtain ⟨v,s,e⟩ := q
  exact ht.single (Z.uniqOp r s ▸ l) e

include Z hw hc ad in
theorem first_arm (hp : Prefix P n c w) (hH : PowerOf H n c) (hd : ProductOf D' H c)
    (ht : MapTo t D' c) (thin : ManyThin P n t c w) : FirstArm P n t c w := by
  intro mu hm
  obtain ⟨z,hz⟩ := Z.empty
  obtain ⟨A,hA,r,cost⟩ := unary_lottery Z hw hc hm ad hH hd ht thin hz
  obtain ⟨F,Y,hf,read,ly,q⟩ := global_hits Z hw hc ad hp hH hA r
  obtain ⟨T,hT,k⟩ := tail_family Z hf
  have bills : FirstCosts T mu c w := by
    refine ⟨hT,?_⟩
    intro m a e
    have d := tail_budget Z hw hc hm (⟨m,hT.domain e⟩ : N B) hf (by
      intro i b y
      obtain ⟨l,j,s,p,g⟩ := read _ _ y
      exact cost i l s j b p g) (k _ _ e)
    exact ⟨d.1,fun _ => d.2⟩
  obtain ⟨v,_,nv,eq⟩ := first_intersection Z hw hm hH hd ht bills P
  obtain ⟨a,l⟩ := Z.cut H (fun e => EveryFirst (e (param t)) (e arg) (e (param T))
    (e (param c)) (e (param w))) (by apply D.EveryFirst)
  refine ⟨v,nv,eq.mpr ⟨a,large_mono Z hw hp.1 ly ?_,fun x hx =>
    (l x).trans ⟨And.right,fun g => ⟨(hH _).mpr hx,g⟩⟩⟩⟩
  intro x hx xy
  obtain ⟨b,me,g⟩ := all_tails Z hw hc ad hf (q x hx xy) hT k
  refine (l _).mpr ⟨(hH _).mpr hx,b,me,?_⟩
  intro y u yc tu yb i E _ f
  obtain ⟨u',tu',h⟩ := g _ yc yb _ _ f
  exact output_unique Z ht tu' tu ▸ (h.resolve_right fun p => p.1 hz).2

include Z hw hc ad in
theorem second_arm (hp : Prefix P n c w) (hH : PowerOf H n c) (hd : ProductOf D' H c)
    (ht : MapTo t D' c) (thin : ManyThin P n t c w) : SecondArm P n t H c w := by
  intro z mu hu avoid hm
  have nz := input_nonempty Z hw hc hH hu
  obtain ⟨A,hA,r,cost⟩ := color_lottery Z hw hc hm ad hp hH hd ht thin hu avoid
  obtain ⟨F,Y,hf,read,ly,q⟩ := global_hits Z hw hc ad hp hH hA r
  obtain ⟨T,hT,k⟩ := tail_family Z hf
  have bills : SecondCosts T mu c w := by
    refine ⟨hT,?_⟩
    intro m a e
    have d := vertical_budget Z hw hc hm (⟨m,hT.domain e⟩ : N B) hf (by
      intro i b y
      obtain ⟨l,j,s,p,g⟩ := read _ _ y
      exact cost i l s j b p g) (k _ _ e)
    exact ⟨d.1,fun _ => d.2⟩
  obtain ⟨_,v,_,_,nv,eq⟩ := second_intersection Z hw hm hH hd ht hu bills P
  obtain ⟨a,l⟩ := Z.cut H (fun e => EverySecond (e (param t)) (e (param z)) (e arg)
    (e (param T)) (e (param c)) (e (param w))) (by apply D.EverySecond)
  refine ⟨v,nv,eq.mpr ⟨a,large_mono Z hw hp.1 ly ?_,fun x hx =>
    (l x).trans ⟨And.right,fun g => ⟨(hH _).mpr hx,g⟩⟩⟩⟩
  intro x hx xy
  obtain ⟨b,me,g⟩ := all_tails Z hw hc ad hf (q x hx xy) hT k
  refine (l _).mpr ⟨(hH _).mpr hx,b,me,?_⟩
  intro y u p yc tu xp yb i E _ f
  obtain ⟨u',tu',h⟩ := g _ yc yb _ _ f
  obtain ⟨p',xp',l⟩ := (h.resolve_left fun r => nz r.1).2
  exact output_unique Z ht tu' tu ▸ hu.single xp' xp ▸ l

#print axioms first_arm
#print axioms second_arm
end IU892Transfer
