import IU4102IntervalCodeMaps
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

theorem PrefixBase.equivOn {Q a S u Z : V} (s : PrefixBase Q a S)
    (ua : sub u a) (d : ∀ x, x ∈ Z → row Q a x) : EquivOnSet Z (meet S u) :=
  ⟨fun x hx i iu => s.refl i (ua i iu) x (d x hx),
   fun x y _ _ h i iu => s.symm i (ua i iu) x y (h i iu),
   fun x y z _ _ _ h k i iu => s.trans i (ua i iu) x y z (h i iu) (k i iu)⟩

/-- Quotienting first at the top and then inside a class at v gives
exactly the quotient of the original raw class at v. -/
theorem FixedDiagram.restrictedClasses (H : ZF V)
    {w a L C E Q W P A G K M X B F' R Y q O u v S p x t D Z : V}
    (h : FixedDiagram w a L C E Q W P A G K M X B F' R Y q O)
    (ha : ord a) (base : PrefixBase Q a S) (pres : Presentation w X O R a Q S p)
    (ua : le u a) (va : le v a) (xt : val p x t)
    (raw : ∀ y, y ∈ D ↔ y ∈ X ∧ meet R u x y)
    (quo : ∀ r, r ∈ Z ↔ row Q a r ∧ meet S u t r) :
    ∃ b, ModelBijection (cls (el D) (meet R v)) (cls (el Z) (meet S v)) b ∧
      ∀ I J, val b I J → ∀ r, r ∈ J ↔ ∃ y, y ∈ I ∧ val p y r := by
  have dx : sub D X := fun y yd => ((raw y).mp yd).1
  have zq := fun r rz => ((quo r).mp rz).1
  have er := h.equivalence (subOfLe ha va) dx
  have es := base.equivOn (subOfLe ha va) zq
  obtain ⟨m,gm,em⟩ := restrictGraph (C := el D) (D := el Z) H pres.quotient
    ⟨D,fun _ => Iff.rfl⟩ dx (fun y r yd yr => (quo r).mpr
      ⟨(typed pres.quotient yr).2,(pres.agree u ua x y t r xt yr).mp ((raw y).mp yd).2⟩)
  have om : onto m (el Z) := by
    intro r rz
    obtain ⟨y,yr⟩ := pres.surj r (zq r rz)
    exact ⟨y,(em y r).mpr ⟨(raw y).mpr ⟨(typed pres.quotient yr).1,
      (pres.agree u ua x y t r xt yr).mpr ((quo r).mp rz).2⟩,yr⟩⟩
  obtain ⟨b,bij,eb⟩ := quotientOfSurjection H er es gm om (fun y z r s yr zs =>
    pres.agree v va y z r s ((em y r).mp yr).2 ((em z s).mp zs).2)
  refine ⟨b,bij,?_⟩
  intro I J ij r
  refine (eb I J ij r).trans ⟨?_,?_⟩
  · rintro ⟨y,yi,yr⟩
    exact ⟨y,yi,((em y r).mp yr).2⟩
  · rintro ⟨y,yi,yr⟩
    exact ⟨y,yi,(em y r).mpr ⟨classMembers (typed bij.graph ij).1 y yi,yr⟩⟩

theorem FixedDiagram.transportForward (H : ZF V)
    {w a L C E Q W P A G K M X B F' R Y q O u v S p d : V}
    (h : FixedDiagram w a L C E Q W P A G K M X B F' R Y q O)
    (ha : ord a) (base : PrefixBase Q a S) (pres : Presentation w X O R a Q S p)
    (ua : le u a) (va : le v a)
    (up : ∀ D, cls (el X) (meet R u) D → emb (cls (el D) (meet R v)) (row Q d)) :
    ∀ Z, cls (row Q a) (meet S u) Z → emb (cls (el Z) (meet S v)) (row Q d) := by
  rintro Z ⟨t,tq,quo⟩
  obtain ⟨x,xt⟩ := pres.surj t tq
  obtain ⟨D,raw⟩ := sep H X (meet R u x) (meetF 1 2 3 0) (push R (push u fun _ => x))
    (by intros; simp only [meetS,push])
  obtain ⟨b,hb,_⟩ := h.restrictedClasses H ha base pres ua va xt raw quo
  have es := base.equivOn (Z := Z) (subOfLe ha va) (fun r rz => ((quo r).mp rz).1)
  obtain ⟨g,ig,_⟩ := invertModelBijection H (internalClassSet H es) hb
  exact compose H ⟨g,ig.graph,ig.inj⟩ (up D ⟨x,(typed pres.quotient xt).1,raw⟩)

theorem FixedDiagram.transportAttainment (H : ZF V)
    {w a L C E Q W P A G K M X B F' R Y q O u v S p d : V}
    (h : FixedDiagram w a L C E Q W P A G K M X B F' R Y q O)
    (ha : ord a) (base : PrefixBase Q a S) (pres : Presentation w X O R a Q S p)
    (ua : le u a) (va : le v a) (dom : internal (row Q a))
    (lo : ∃ D, cls (el X) (meet R u) D ∧ emb (row Q d) (cls (el D) (meet R v))) :
    ∃ Z, AtCut Q S a u Z ∧ emb (row Q d) (cls (el Z) (meet S v)) := by
  obtain ⟨D,⟨x,xx,raw⟩,low⟩ := lo
  obtain ⟨t,xt⟩ := total pres.quotient xx
  obtain ⟨T,eT⟩ := dom
  obtain ⟨Z,eZ⟩ := sep H T (meet S u t) (meetF 1 2 3 0) (push S (push u fun _ => t))
    (by intros; simp only [meetS,push])
  have quo (r : V) : r ∈ Z ↔ row Q a r ∧ meet S u t r :=
    (eZ r).trans (and_congr_left fun _ => eT r)
  obtain ⟨b,hb,_⟩ := h.restrictedClasses H ha base pres ua va xt raw quo
  exact ⟨Z,⟨t,(typed pres.quotient xt).2,quo⟩,compose H low ⟨b,hb.graph,hb.inj⟩⟩

theorem diagonalAttainment (H : ZF V) {w a L C E Q S u d : V}
    (ha : ord a) (tw : tower w a L C E Q) (base : PrefixBase Q a S) (ua : le u a)
    (inh : ∃ y, row Q a y) (td : tail u u d) :
    ∃ Z, AtCut Q S a u Z ∧ emb (row Q d) (cls (el Z) (meet S u)) := by
  have su := subOfLe ha ua
  have da := leTrans ha (lengthLe H (leOrd ha ua) td) ua
  have eq := zeroRow H tw da (reverseTail (fun _ h => h) td)
  obtain ⟨T,tT⟩ := rowSet tw.2.2.1 (show le a a from .inr rfl)
  obtain ⟨x,qx⟩ := inh
  have et := base.equivOn (Z := T) su (fun r h => (tT r).mp h)
  obtain ⟨m,gm,_,_,_⟩ := classGraph H et.1 et.2.1 et.2.2
  obtain ⟨Z,xz⟩ := total gm ((tT x).mpr qx)
  have typ : el T = row Q a := funext fun r => propext (tT r)
  have cz : cls (row Q a) (meet S u) Z := typ ▸ (typed gm xz).2
  have ez := base.equivOn (Z := Z) su (classMembers cz)
  obtain ⟨p,gp,_,_,_⟩ := classGraph H ez.1 ez.2.1 ez.2.2
  refine ⟨Z,cz,?_⟩
  obtain ⟨t,tq,e⟩ := cz
  obtain ⟨j,tj⟩ := total gp ((e t).mpr ⟨tq,fun i iu => base.refl i (su i iu) t tq⟩)
  exact singletonEmb H (fun y hy => (eq y).mp hy) ((eq d).mpr rfl) (typed gp tj).2

end IU4102.Native
