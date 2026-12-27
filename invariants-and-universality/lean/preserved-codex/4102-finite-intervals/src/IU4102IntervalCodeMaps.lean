import IU4102RawIntervalDescent
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

/-- Code maps, before division by any equivalence. The two domains are
different. The upper construction may depend on the entire fixed class.
The lower construction must put its full range into one prefix class. -/
def RelativeCoding (X R C E u v d : V) : Prop :=
  ∀ D, cls (el X) (meet R u) D → ∃ f, graph f (el D) (row C d) ∧
    ∀ x y s t, val f x s → val f y t → (meet R v x y ↔ rel E d s t)

def RelativePlacing (X R C E u v d : V) : Prop :=
  ∃ f, graph f (row C d) (el X) ∧
    ∀ x y s t, val f x s → val f y t → meet R u s t ∧ (rel E d x y ↔ meet R v s t)

theorem strictTailPositive (H : ZF V) {u v d : V} (uv : u ∈ v) (td : tail u v d) :
    ¬ void d := by
  obtain ⟨_,_,g,s,_⟩ := td
  obtain ⟨i,iu⟩ := s u uv (noSelfMem H u)
  exact fun h => h i (typed g iu).1

theorem FixedDiagram.upperFromCoding (H : ZF V)
    {w a L C E Q W P A G K M X B F' R Y q O u v d : V}
    (h : FixedDiagram w a L C E Q W P A G K M X B F' R Y q O)
    (ha : ord a) (lad : ladder w a L) (tw : tower w a L C E Q)
    (uv : u ∈ v) (va : le v a) (td : tail u v d)
    (coding : d ≠ v → RelativeCoding X R C E u v d) :
    ∀ D, cls (el X) (meet R u) D → emb (cls (el D) (meet R v)) (row Q d) := by
  intro D cd
  have dx : sub D X := classMembers cd
  by_cases e : d = v
  · subst d
    exact h.prefixBound H ha lad tw va (fun z => z u uv) dx
  obtain ⟨f,gf,ef⟩ := coding e D cd
  have da := leTrans ha (lengthLe H (leOrd ha va) td) va
  obtain ⟨p,gp,_,kp,_⟩ := quotientMap H tw lad ha da (strictTailPositive H uv td)
  have eq := h.equivalence (subOfLe ha va) dx
  obtain ⟨t,gt,ot,kt,_⟩ := classGraph H eq.1 eq.2.1 eq.2.2
  obtain ⟨g,gg,ig,_⟩ := descendExact H (internalClassSet H eq) gt ot gp gf (by
    intro x y s t xs yt
    exact (kt x y (typed gf xs).1 (typed gf yt).1).trans
      ((ef x y s t xs yt).trans (kp s t (typed gf xs).2 (typed gf yt).2).symm))
  exact ⟨g,gg,ig⟩

theorem FixedDiagram.attainFromPlacement (H : ZF V)
    {w a L C E Q W P A G K M X B F' R Y q O u v d : V}
    (h : FixedDiagram w a L C E Q W P A G K M X B F' R Y q O)
    (ha : ord a) (lad : ladder w a L) (tw : tower w a L C E Q)
    (uv : u ∈ v) (va : le v a) (td : tail u v d)
    (placing : RelativePlacing X R C E u v d) :
    ∃ D, cls (el X) (meet R u) D ∧ emb (row Q d) (cls (el D) (meet R v)) := by
  obtain ⟨f,gf,ef⟩ := placing
  have da := leTrans ha (lengthLe H (leOrd ha va) td) va
  obtain ⟨x,dx⟩ := total h.defaults da
  obtain ⟨s,xs⟩ := total gf (h.codes d x dx)
  obtain ⟨D,eD⟩ := sep H X (meet R u s) (meetF 1 2 3 0) (push R (push u fun _ => s))
    (by intros; simp only [meetS,push])
  have cd : cls (el X) (meet R u) D := ⟨s,(typed gf xs).2,eD⟩
  have fd : graph f (row C d) (el D) :=
    retype gf fun y t yt => (eD t).mpr ⟨(typed gf yt).2,(ef x y s t xs yt).1⟩
  have eq := h.equivalence (subOfLe ha va) (show sub D X from classMembers cd)
  obtain ⟨t,gt,_,kt,_⟩ := classGraph H eq.1 eq.2.1 eq.2.2
  obtain ⟨p,gp,op,kp,_⟩ := quotientMap H tw lad ha da (strictTailPositive H uv td)
  obtain ⟨g,gg,ig,_⟩ := descendExact H (rowSet tw.2.2.1 da) gp op gt fd (by
    intro x y s t xs yt
    exact (kp x y (typed fd xs).1 (typed fd yt).1).trans
      ((ef x y s t xs yt).2.trans (kt s t (typed fd xs).2 (typed fd yt).2).symm))
  exact ⟨D,cd,g,gg,ig⟩

theorem FixedDiagram.presentFromZeroPlacement (H : ZF V)
    {w a L C E Q W P A G K M X B F' R Y q O z : V}
    (h : FixedDiagram w a L C E Q W P A G K M X B F' R Y q O)
    (ha : ord a) (pa : ¬ void a) (lad : ladder w a L) (tw : tower w a L C E Q)
    (zz : void z) (placing : RelativePlacing X R C E z a a) :
    emb (row Q a) (el Y) ∧ ∃ b p S, ModelBijection (el Y) (row Q a) b ∧
      (∀ x y, val p x y ↔ ∃ r, val q x r ∧ val b r y) ∧
      Presentation w X O R a Q S p ∧ PrefixBase Q a S := by
  obtain ⟨D,cd,lo⟩ := h.attainFromPlacement H ha lad tw (emptyBelow H zz ha pa)
    (.inr rfl) (baseTail H zz a ha) placing
  have e : D = X := by
    obtain ⟨x,_,ex⟩ := cd
    exact ext H fun y => (ex y).trans ⟨And.left,fun hy => ⟨hy,fun i iz => (zz i iz).elim⟩⟩
  subst D
  have eY : cls (el X) (meet R a) = el Y := funext fun y => propext (h.classes y).symm
  have low : emb (row Q a) (el Y) := eY ▸ lo
  obtain ⟨Z,hZ⟩ := rowSet tw.2.2.1 (show le a a from .inr rfl)
  have typ : row Q a = el Z := funext fun y => propext (hZ y).symm
  obtain ⟨g,gg,ig⟩ := (show emb (el Z) (el Y) from typ ▸ low)
  obtain ⟨f,gf,if'⟩ := (show emb (el Y) (el Z) from typ ▸ h.descends pa)
  obtain ⟨b,gb,ib,ob,_⟩ := internalBernstein H gf ig gg if'
  have bij : ModelBijection (el Y) (row Q a) b := typ.symm ▸
    (show ModelBijection (el Y) (el Z) b from ⟨gb,ib,ob⟩)
  obtain ⟨p,gp,ep⟩ := chain H h.quotient.1 gb
  have lp : LabelQuotient X Z a F' p := by
    refine ⟨gp,?_,?_⟩
    · intro t tz
      obtain ⟨y,yt⟩ := ob t tz
      obtain ⟨x,xy⟩ := h.quotient.2.1 y (typed gb yt).1
      exact ⟨x,(ep x t).mpr ⟨y,xy,yt⟩⟩
    · intro x y hx hy
      refine Iff.trans ?_ (h.quotient.2.2 x y hx hy)
      constructor
      · rintro ⟨t,xt,yt⟩
        obtain ⟨m,xm,mt⟩ := (ep x t).mp xt
        obtain ⟨n,yn,nt⟩ := (ep y t).mp yt
        exact ⟨m,xm,(ib n m t nt mt) ▸ yn⟩
      · rintro ⟨r,xr,yr⟩
        obtain ⟨t,rt⟩ := total gb (typed h.quotient.1 xr).2
        exact ⟨t,(ep x t).mpr ⟨r,xr,rt⟩,(ep y t).mpr ⟨r,yr,rt⟩⟩
  obtain ⟨_,S,pres,base,agree⟩ := prefixPresentation H ha h.labels lp h.basis hZ
  refine ⟨low,b,p,S,bij,ep,⟨h.basis,h.relations,pres.quotient,pres.surj,?_⟩,base⟩
  intro j ja x y s t xs yt
  have hx := (typed gp xs).1
  have hy := (typed gp yt).1
  exact (h.cut (subOfLe ha ja) hx hy).trans
    ((forall_congr' fun i => imp_congr_right fun ij =>
      (h.comparison i x y (subOfLe ha ja i ij)).symm).trans
        ((agree j ja x y hx hy).symm.trans (pres.agree j ja x y s t xs yt)))

end IU4102.Native
