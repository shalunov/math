import IU4102BijectionClasses
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

theorem prefixPullbackBase {a Q Q' P R b : V} (G : PrefixGeometry Q a P)
    (f : ModelBijection (row Q' a) (row Q a) b) (gR : fam R (el a))
    (eR : ∀ i x y, rel R i x y ↔ i ∈ a ∧ ∃ u v, val b x u ∧ val b y v ∧ rel P i u v) :
    PrefixBase Q' a R := by
  refine ⟨gR,?_ ,?_ ,?_ ,?_⟩
  · intro i ia x cx
    obtain ⟨u,xu⟩ := total f.graph cx
    exact (eR i x x).mpr ⟨ia,u,u,xu,xu,G.refl i ia u (typed f.graph xu).2⟩
  · intro i ia x y xy
    obtain ⟨_,u,v,xu,yv,uv⟩ := (eR i x y).mp xy
    exact (eR i y x).mpr ⟨ia,v,u,yv,xu,G.symm i ia u v uv⟩
  · intro i ia x y z xy yz
    obtain ⟨_,u,v,xu,yv,uv⟩ := (eR i x y).mp xy
    obtain ⟨_,v',t,yv',zt,vt⟩ := (eR i y z).mp yz
    have e := unique f.graph yv' yv
    subst v'
    exact (eR i x z).mpr ⟨ia,u,t,xu,zt,G.trans i ia u v t uv vt⟩
  · intro x y cx cy xy
    obtain ⟨u,xu⟩ := total f.graph cx
    obtain ⟨v,yv⟩ := total f.graph cy
    exact f.inj x y u xu ((G.top u v (typed f.graph xu).2 (typed f.graph yv).2
      ((pulledPrefixMeet (fun _ h => h) f.graph eR xu yv).mp xy)).symm ▸ yv)

theorem prefixPullbackMeetEquiv {a Q Q' P R b B : V} (G : PrefixGeometry Q a P)
    (f : ModelBijection (row Q' a) (row Q a) b) (gR : fam R (el a))
    (eR : ∀ i x y, rel R i x y ↔ i ∈ a ∧ ∃ u v, val b x u ∧ val b y v ∧ rel P i u v)
    {S : V} (sa : sub S a) (cx : ∀ x, x ∈ B → row Q' a x) :
    EquivOnSet B (meet R S) := by
  have B' := prefixPullbackBase G f gR eR
  exact ⟨fun x h i wi => B'.refl i (sa i wi) x (cx x h),
    fun x y _ _ h i wi => B'.symm i (sa i wi) x y (h i wi),
    fun x y z _ _ _ h k i wi => B'.trans i (sa i wi) x y z (h i wi) (k i wi)⟩

theorem classMembers {X : V → Prop} {R : V → V → Prop} {A : V}
    (c : cls X R A) : ∀ x, x ∈ A → X x := by
  obtain ⟨_,_,e⟩ := c
  exact fun x xa => ((e x).mp xa).1

/-- Transfer the actual interval upper and attainment, and the
same raw presentation, to any other allowed choice of ladder.
The supplied geometry remains substantive; it is not inferred
from rank cardinality alone. -/
theorem transportPrefixGeometry (H : ZF V)
    {w a L L' C E Q C' E' Q' P X B W p : V}
    (hw : omega w) (ha : ord a) (old : ladder w a L) (new : ladder w a L')
    (t : tower w a L C E Q) (t' : tower w a L' C' E' Q') (cnt : emb (el a) (el w))
    (G : PrefixGeometry Q a P) (lo : Attained Q P a)
    (present : Presentation w X B W a Q P p) :
    ∃ R q, PrefixGeometry Q' a R ∧ Attained Q' R a ∧ Presentation w X B W a Q' R q := by
  have aa : le a a := .inr rfl
  have int := rowSet t.2.2.1 aa
  have int' := rowSet t'.2.2.1 aa
  obtain ⟨b,bf⟩ := quotientRowBijection H hw ha new old t' t cnt aa
  obtain ⟨b',bf',be⟩ := invertModelBijection H int bf
  obtain ⟨R,gR,eR⟩ := actualPrefixPullback H bf.graph int'
  have base := prefixPullbackBase G bf gR eR
  have rows := actualCrossLadderRows H hw ha old new t t' cnt
  have pull (S : V) (sa : sub S a) : ∀ x y u v, val b x u → val b y v → (meet R S x y ↔ meet P S u v) :=
    fun _ _ _ _ => pulledPrefixMeet sa bf.graph eR
  have fwd : PrefixGeometry Q' a R := by
    refine ⟨gR,base.refl,base.symm,base.trans,base.top,?_⟩
    intro u v d ou ov ua va vu td A cA
    obtain ⟨D,g,cD,bg,eg⟩ := actualImageClass H int bf (pull u ua) cA
    have eA := prefixPullbackMeetEquiv G bf gR eR va (classMembers cA)
    have eD : EquivOnSet D (meet P v) := prefixMeet G va (classMembers cD)
    have lower : emb (cls (el A) (meet R v)) (cls (el D) (meet P v)) :=
      classEmbAlongBijection H eA eD bg fun x y s t xs yt =>
        pull v va x y s t ((eg x s).mp xs).2 ((eg y t).mp yt).2
    have da := leTrans ha (lengthLe H ov td) (leOfSub H ov ha va)
    exact compose H lower (compose H (G.forward u v d ou ov ua va vu td D cD) (rows d da).1)
  have low : Attained Q' R a := by
    intro u v d uv va td
    have ua := leTrans ha uv va
    have us := subOfLe ha ua
    have vs := subOfLe ha va
    obtain ⟨D,cD,lD⟩ := lo u v d uv va td
    have diff (x y s t : V) (xs : val b' x s) (yt : val b' y t) :
        meet P u x y ↔ meet R u s t :=
      (pull u us s t x y ((be x s).mp xs) ((be y t).mp yt)).symm
    obtain ⟨A,g,cA,bg,eg⟩ := actualImageClass H int' bf' diff cD
    have eD : EquivOnSet D (meet P v) := prefixMeet G vs (classMembers cD)
    have eA := prefixPullbackMeetEquiv G bf gR eR vs (classMembers cA)
    have lower : emb (cls (el D) (meet P v)) (cls (el A) (meet R v)) :=
      classEmbAlongBijection H eD eA bg fun x y s t xs yt =>
        (pull v vs s t x y ((be x s).mp ((eg x s).mp xs).2) ((be y t).mp ((eg y t).mp yt).2)).symm
    have da := leTrans ha (lengthLe H (leOrd ha va) td) va
    exact ⟨A,cA,compose H (rows d da).2 (compose H lD lower)⟩
  obtain ⟨q,gq,eq⟩ := chain H present.quotient bf'.graph
  have sq : onto q (row Q' a) := by
    intro x cx
    obtain ⟨u,ux⟩ := bf'.onto x cx
    obtain ⟨y,yu⟩ := present.surj u (typed bf'.graph ux).1
    exact ⟨y,(eq y x).mpr ⟨u,yu,ux⟩⟩
  refine ⟨R,q,fwd,low,⟨present.basis,present.ranks,gq,sq,?_⟩⟩
  intro j ja x y u v xu yv
  obtain ⟨s,xs,su⟩ := (eq x u).mp xu
  obtain ⟨t,yt,tv⟩ := (eq y v).mp yv
  exact (present.agree j ja x y s t xs yt).trans
    (pull j (subOfLe ha ja) u v s t ((be s u).mp su) ((be t v).mp tv)).symm

/-- After the geometric and AD result has been established on one
spaced raw presentation, the exact original bounds apply with any
allowed target cofinal or identity ladder, no consistency assumption. -/
theorem boundsOnAnyLadder (H : ZF V)
    {w a L L' C E Q C' E' Q' P X B W p θ R U : V}
    (hw : omega w) (ha : ord a) (old : ladder w a L) (new : ladder w a L')
    (t : tower w a L C E Q) (t' : tower w a L' C' E' Q') (cnt : emb (el a) (el w))
    (G : PrefixGeometry Q a P) (lo : Attained Q P a) (present : Presentation w X B W a Q P p)
    (sim : Simultaneous w X B W a) (oθ : ord θ) (hr : rules R θ) (u : sub U θ) :
    bounds Q' a θ R U := by
  obtain ⟨P',p',g',lo',present'⟩ := transportPrefixGeometry H hw ha old new t t' cnt G lo present
  exact boundsFromActualGeometry H hw ha new t' hr oθ u g' lo' present' sim

end IU4102.Native
