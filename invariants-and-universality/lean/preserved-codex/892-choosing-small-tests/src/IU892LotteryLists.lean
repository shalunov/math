import IU892LotteryFraction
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

variable {L Y f' u h o : X} (ad : AD w)

include hc hm ad in
theorem unary_fraction {p q r j : N B} (pq : p < q)
    (ht : MapTo t Y c) (hz : EmptySet z) (kw : k ∈ₘ w) (j0 : 0 < j)
    (rate : BelowHalf r.v j.v)
    (slot : UnarySlot L r.v c mu j.v w k) (read : ReadList L f' z t u U H c w)
    (xh : x ∈ₘ H)
    (growth : ∀ b T, Binary b → PowerOf T k b →
      ∃ g, MapTo g (need r q).v T ∧ InjectiveOn g ∧ ∀ i a, Get g i a → Usable t x U a c w) :
    Above f' x p.v q.v w := by
  obtain ⟨b,T,z',R,hb,hT,hz',F',cond⟩ := slot
  obtain rfl := Z.uniqEmpty hz' hz
  obtain ⟨F,n,g,hF,nw,_,hR,mg,ig,og,rw'⟩ := F'
  obtain ⟨I,m,l,ret,mw,mp,gl,ml,il,ol,q'⟩ := cond
  obtain ⟨m',_,_,gl',v,ev⟩ := read
  obtain rfl := gl'.dom_eq Z gl
  let len : N B := ⟨m',mw⟩
  let all : N B := ⟨n,nw⟩
  have size := half_retained Z hw hc hm (n:=all) (p:=len) j0 rate hb hT hF mg ig og
    hR rw' ret ⟨l,ml,il,ol⟩
  obtain ⟨g',h',ig',ge⟩ := submap Z mg ig (v:=I)
    (fun i a => by obtain ⟨_,e,_⟩ := (ret _).mp a; exact hR.domain e)
  obtain ⟨a,b',c',r'⟩ := compose Z ml il h' ig'
  obtain ⟨W,hW,iW,eW⟩ := growth b T hb hT
  have zq : z' ∈ₘ r.v := by
    rw [Z.uniqEmpty hz' (zero_empty Z hw)]
    exact IU823FO.llt (IU823FO.zle _) (rate_arith Z hw rate)
  refine lottery_fraction Z hw (n:=len) (r:=r) pq (as_pos Z hw mp) v hF ⟨g,mg,ig,og⟩
    (card_identity Z _) b' c' size hW iW zq ?_
  intro i u' k y E l' wy mark f
  obtain ⟨B',ib⟩ := gl.2.1 i (v.domain f)
  obtain ⟨j,ij,jp⟩ := r' _ _ l'
  have code := (rw' _ _ _ (ge _ _ jp) (q' _ _ _ ij ib)).1
  exact (ev _ _ _ ib f x).mpr ⟨xh,(unary_match_iff Z hw ad hc ht hz' hb kw hT
    ((hF _).mp (b'.range l')) code).mpr ⟨y,mark,eW _ _ wy⟩⟩

include hc ad in
theorem color_fraction {p q r : N B} (pq : p < q) (ht : MapTo t Y c)
    (hu : MapTo u H c) (hz : ¬ EmptySet z) (hv : Get u x v) (va : v ∈ₘ a)
    (kw : k ∈ₘ w) (hb : Binary b) (hT : PowerOf T k b)
    (size : CardAs r.v V) (marker : o ∈ₘ V) (sub : Sub o v)
    (slot : ColorList L T V a c mu d j w) (read : ReadList L f' z t u U H c w)
    (growth : ∃ g, MapTo g (need r q).v T ∧ InjectiveOn g ∧ ∀ i a, Get g i a → Usable t x U a c w) :
    Above f' x p.v q.v w := by
  obtain ⟨F,n,g,hF,nw,np,hL,mg,ig,og,rw'⟩ := slot
  obtain ⟨m,_,_,gl',e,ev⟩ := read
  obtain rfl := gl'.dom_eq Z hL
  let len : N B := ⟨m,nw⟩
  obtain ⟨W,hW,iW,eW⟩ := growth
  refine lottery_fraction Z hw (n:=len) (l:=len) (r:=r) pq (as_pos Z hw np) e hF
    ⟨g,mg,ig,og⟩ size mg ig (IU823FO.leP _ _) hW iW marker ?_
  intro i p k y E l wy mark f
  obtain ⟨b',ib⟩ := hL.2.1 i (e.domain f)
  exact (ev _ _ _ ib f x).mpr ⟨hu.1.domain hv,(match_iff Z hw ad hc ht hu hz hv hb kw hT
    ((hF _).mp (mg.range l)) (rw' _ _ _ l ib)).mpr ⟨va,y,o,mark,sub,eW _ _ wy⟩⟩

#print axioms unary_fraction
#print axioms color_fraction
end IU892Transfer
