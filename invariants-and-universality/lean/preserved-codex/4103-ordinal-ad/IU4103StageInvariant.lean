import IU4103Projection
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4103
open IU4102 Form
universe u
variable {V : Type u} [Membership V V]
variable {a b c d e f g h i j k l m n p q r s t u' v w x y z : V}
variable {Q θ R C D J U S T Z W B : V}

def coversAt (Q a θ R C t j : V) := ∀ q U, ord q → sub q t → endpoint t q →
  sub U θ → canReach Q a θ R C q U → ∀ v, sup j U v → sub q v

def solved (Q a θ R C t j : V) := competing Q a θ R C t j ∧ coversAt Q a θ R C t j

theorem beforeCut (H : ZF V) (ou : ord u') (h : tail u' a d) :
    ∃ q, ord q ∧ endpoint a q ∧ sub q u' ∧ tail q a d := by
  obtain ⟨L,l⟩ := adjunction H u' u'
  obtain ⟨E,e⟩ := sep H L (fun x => tail x a d) (tailF 0 1 2)
    (push a (fun _ => d)) (by intro; simp only [tailS,push])
  obtain ⟨q,hq,m⟩ := H.2.1 E (fun z => z u' ((e _).mpr ⟨(l _).mpr (.inr rfl),h⟩))
  obtain ⟨b,t⟩ := (e _).mp hq
  have u := (l _).mp b
  have s := subOfLe ou u
  exact ⟨q,ordLe ou u,⟨d,t,fun r hr tr' => m r hr ((e r).mpr
    ⟨(l r).mpr (.inl (s _ hr)),tr'⟩)⟩,s,t⟩

theorem topEndpoint (H : ZF V) (ot : ord t) : endpoint t t := by
  obtain ⟨e,h⟩ := tailExists H t ot
  have v := reverseTail (subId _) h
  refine ⟨e,h,?_⟩
  rintro r rt ⟨_,_,g,p,_⟩
  obtain ⟨i,z⟩ := p r rt (irr H _)
  exact v _ (typed g z).1

theorem reachesTop (H : ZF V) (oa : ord a) (ot : ord t) (s : solved Q a θ R C t j)
    (l : sub U θ) (r : canReach Q a θ R C t U) : sup j U t := by
  have g := vNarrow H oa ot s.1.1.1 s.1.2.1
  obtain ⟨v,k,u⟩ := supExists H ot g U
  exact subEq H u (s.2 t U ot (subId _) (topEndpoint H ot) l r v k) ▸ k

def advances (θ h j : V) := ∀ U, sub U θ → ∀ x y, sup h U x → sup j U y → sub x y
def reachesAll (Q a θ R C t j : V) := ∀ U, sub U θ → canReach Q a θ R C t U → sup j U t

theorem extendCover (H : ZF V) (oa : ord a) (ot : ord t) (lb : lastBase t b)
    (old : solved Q a θ R C b h) (keep : advances θ h j)
    (reach : reachesAll Q a θ R C t j) : coversAt Q a θ R C t j := by
  intro q U oq qt e k r v l
  rcases leSub H oq ot qt with m|m
  · obtain ⟨qb,ep⟩ := lowerEndpoint H ot lb oq m e
    obtain ⟨y,p,_⟩ := supExists H oa old.1.1.1 U
    exact subTrans (old.2 q U oq qb ep k r y p) (keep _ k y v p l)
  · subst q
    have eq := supEq H (reach U k r) l
    subst v; exact subId _

theorem inheritedRule (H : ZF V) (oa : ord a) (mo : rowMono Q a)
    (old : adm Q a θ R h) (hp : p ∈ R) (hr : rule p S T Z)
    (k : sup h T y) (l : sup h S x) (xs : sub x s) (g : tail s y d) : allows Q d Z := by
  obtain ⟨u,v,e,hu,hv,te,al⟩ := old.2 p S T Z hp hr
  have ex := supEq H hu l
  have ey := supEq H hv k
  subst u v
  have oy := ordSup oa old.1 k
  exact allowDown H mo (tailAntitone H xs g te)
    (leTrans oa (lengthLe H oy te) (leSub H oy oa (subSup oa old.1 k))) al

/-- At the final endpoint use a global witness attaining t. The argument
uses every conditioning set separately and takes no family of witnesses. -/
theorem atTopRule (H : ZF V) (oa : ord a) (ot : ord t) (ta : le t a)
    (mo : rowMono Q a) (hp : p ∈ R) (hr : rule p S T Z) (sθ : sub S θ)
    (cov : coversAt Q a θ R C t j) (r : canReach Q a θ R C t T)
    (js : sup j S s) (ds : tail s t d) : allows Q d Z := by
  obtain ⟨i,g,k⟩ := truncate H oa ot ta mo r
  obtain ⟨x,y,e,u,v,l,z⟩ := g.1.2 p S T Z hp hr
  have yt := supEq H v k
  subst y
  have gt := vNarrow H oa ot g.1.1 g.2.1
  obtain ⟨q,oq,eq,qx,hq⟩ := beforeCut H (ordSup ot gt u) l
  have qs := cov q S oq (subTrans qx (subSup ot gt u)) eq sθ
    ⟨i,x,g.1,g.2.2,u,qx⟩ s js
  exact allowDown H mo (tailAntitone H qs ds hq) (leTrans oa (lengthLe H ot l) ta) z

/-- A retained high contribution uses either retention above b, or
the plateau equality at the preceding endpoint of b. -/
theorem atHighRule (H : ZF V) (oa : ord a) (ob : ord b)
    (mo : rowMono Q a) (hp : p ∈ R) (hr : rule p S T Z) (sθ : sub S θ)
    (old : solved Q a θ R C b h) (keep : advances θ h j)
    (gi : adm Q a θ R i) (cap : obeysCaps C i)
    (hi : ∀ u, sup i S u → b ∈ u → sub u s)
    (js : sup j S s) (it : sup i T v) (bv : b ∈ v)
    (ds : tail s v d) : allows Q d Z := by
  obtain ⟨x,k,_⟩ := supExists H oa gi.1 S
  have ox := ordSup oa gi.1 k
  rcases compareOrd H ox ob with l|l
  · have xb := subOfLe ob l
    obtain ⟨r,t⟩ := tailExists H x ob
    obtain ⟨q,oq,eq,qx,rq⟩ := beforeCut H ox t
    obtain ⟨y,u,_⟩ := supExists H oa old.1.1.1 S
    have qs := subTrans (old.2 q S oq (subTrans qx xb) eq sθ ⟨i,x,gi,cap,k,qx⟩ y u)
      (keep S sθ y s u js)
    obtain ⟨x',v',e,lx,lv,te,al⟩ := gi.2 p S T Z hp hr
    have eqx := supEq H lx k
    have eqv := supEq H lv it
    subst x' v'
    have ov := ordSup oa gi.1 it
    have he := extendPlateau H ox oq ob ov xb (subTrans qx xb) (ov.1 _ bv) t rq te
    exact allowDown H mo (tailAntitone H qs ds he)
      (leTrans oa (lengthLe H ov te) (leSub H ov oa (subSup oa gi.1 it))) al
  · exact inheritedRule H oa mo gi hp hr it k (hi x k l) ds
end IU4103
