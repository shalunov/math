import IU4102Cost
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

def MeetEquivOn (A K S : V) : Prop :=
  (∀ x, x ∈ A → meet K S x x) ∧
  (∀ x y, x ∈ A → y ∈ A → meet K S x y → meet K S y x) ∧
  ∀ x y z, x ∈ A → y ∈ A → z ∈ A → meet K S x y → meet K S y z → meet K S x z

theorem restrictedQuotientEmb (H : ZF V) {A D P K S T m : V} {B C : V → Prop}
    (gm : graph m B C)
    (hA : ∀ x, x ∈ A → B x)
    (mv : ∀ x u, x ∈ A → val m x u → u ∈ D)
    (es : MeetEquivOn A P S) (et : MeetEquivOn D K T)
    (h : ∀ x y u v, x ∈ A → y ∈ A → val m x u → val m y v →
      (meet P S x y ↔ meet K T u v)) :
    emb (cls (el A) (meet P S)) (cls (el D) (meet K T)) := by
  obtain ⟨d,gd,sd,kd,_⟩ := classGraph H es.1 es.2.1 es.2.2
  obtain ⟨f,gf,_,kf,_⟩ := classGraph H et.1 et.2.1 et.2.2
  obtain ⟨r,gr,er⟩ := restrictGraph (C := el A) (D := el D) H gm
    ⟨A,fun _ => Iff.rfl⟩ hA mv
  obtain ⟨b,gb,eb⟩ := chain H gr gf
  have ker (x y : V) (hx : x ∈ A) (hy : y ∈ A) : kernel d x y ↔ kernel b x y := by
    obtain ⟨u,ru⟩ := total gr hx
    obtain ⟨v,rv⟩ := total gr hy
    obtain ⟨U,fu⟩ := total gf (typed gr ru).2
    obtain ⟨V',fv⟩ := total gf (typed gr rv).2
    exact (kd x y hx hy).trans ((h x y u v hx hy ((er x u).mp ru).2 ((er y v).mp rv).2).trans
      ((kf u v (typed gr ru).2 (typed gr rv).2).symm.trans ((kerEq gf fu fv).trans
        (kerEq gb ((eb x U).mpr ⟨u,ru,fu⟩) ((eb y V').mpr ⟨v,rv,fv⟩)).symm)))
  obtain ⟨g,gg,eg⟩ := descend H (diagramClassSet H gd sd) gd sd gb (by
    rintro x y ⟨U,xU,yU⟩
    exact (ker x y (typed gd xU).1 (typed gd yU).1).mp ⟨U,xU,yU⟩)
  refine ⟨g,gg,?_⟩
  intro U V' z l k
  obtain ⟨x,xU,xz⟩ := (eg U z).mp l
  obtain ⟨y,yV,yz⟩ := (eg V' z).mp k
  exact (kerEq gd xU yV).mp ((ker x y (typed gd xU).1 (typed gd yV).1).mpr ⟨z,xz,yz⟩)

theorem legalMeet {Q a θ R K S D : V} (L : legal Q a θ R K)
    (hs : sub S θ) (dom : ∀ x, x ∈ D → row Q a x) : MeetEquivOn D K S := by
  exact ⟨fun x hx i hi => (L.2.1 i (hs i hi)).2.1 x (dom x hx),
    fun x y _ _ h i hi => (L.2.1 i (hs i hi)).2.2.1 x y (h i hi),
    fun x y z _ _ _ h k i hi => (L.2.1 i (hs i hi)).2.2.2 x y z (h i hi) (k i hi)⟩

theorem prefixMeet {Q a P S A : V} (G : PrefixGeometry Q a P)
    (sa : sub S a) (dom : ∀ x, x ∈ A → row Q a x) : MeetEquivOn A P S := by
  exact ⟨fun x hx i hi => G.refl i (sa i hi) x (dom x hx),
    fun x y _ _ h i hi => G.symm i (sa i hi) x y (h i hi),
    fun x y z _ _ _ h k i hi => G.trans i (sa i hi) x y z (h i hi) (k i hi)⟩

theorem classImage (H : ZF V) {Q a P θ K j m A S u : V}
    (h : CutPullback Q a P θ K j m) (hs : sub S θ) (uS : sup j S u)
    (dom : internal (row Q a)) (cl : cls (row Q a) (meet P u) A) :
    ∃ D, cls (row Q a) (meet K S) D ∧ ∀ x v, x ∈ A → val m x v → v ∈ D := by
  obtain ⟨x,hx,clx⟩ := cl
  obtain ⟨y,xy⟩ := total h.2.1 hx
  obtain ⟨B,b⟩ := dom
  obtain ⟨D,eD⟩ := sep H B (meet K S y) (meetF 1 2 3 0) (push K (push S fun _ => y))
    (by intro; simp only [meetS,push])
  have d (v : V) : v ∈ D ↔ row Q a v ∧ meet K S y v :=
    (eD v).trans (and_congr_left fun _ => b v)
  exact ⟨D,⟨y,(typed h.2.1 xy).2,d⟩,fun z v hz zv => (d v).mpr
    ⟨(typed h.2.1 zv).2,(pullbackMeet h hs uS xy zv).mpr ((clx z).mp hz).2⟩⟩

theorem classCarries (H : ZF V) {Q a P θ K j m S u A : V}
    (h : CutPullback Q a P θ K j m) (hs : sub S θ) (uS : sup j S u)
    (dom : internal (row Q a)) (cl : cls (row Q a) (meet P u) A) :
    ∃ D, cls (row Q a) (meet K S) D ∧ emb (el A) (el D) := by
  obtain ⟨D,hd,mv⟩ := classImage H h hs uS dom cl
  obtain ⟨_,_,ce⟩ := cl
  obtain ⟨r,gr,er⟩ := restrictGraph (C := el A) (D := el D) H h.2.1
    ⟨A,fun _ => Iff.rfl⟩ (fun x hx => ((ce x).mp hx).1) mv
  exact ⟨D,hd,r,gr,fun x y z l k => h.2.2.1 x y z ((er x z).mp l).2 ((er y z).mp k).2⟩

theorem classIntervalCarries (H : ZF V) {Q a P θ R K j m S T u v A : V}
    (G : PrefixGeometry Q a P) (ha : ord a) (L : legal Q a θ R K)
    (h : CutPullback Q a P θ K j m) (hs : sub S θ) (ht : sub T θ)
    (uS : sup j S u) (vT : sup j T v) (dom : internal (row Q a))
    (cl : cls (row Q a) (meet P u) A) :
    ∃ D, cls (row Q a) (meet K S) D ∧
      emb (cls (el A) (meet P v)) (cls (el D) (meet K T)) := by
  obtain ⟨D,hd,mv⟩ := classImage H h hs uS dom cl
  obtain ⟨_,_,ec⟩ := cl
  have dcl := hd
  obtain ⟨_,_,ed⟩ := hd
  have A_dom (x : V) (hx : x ∈ A) := ((ec x).mp hx).1
  have D_dom (x : V) (hx : x ∈ D) := ((ed x).mp hx).1
  exact ⟨D,dcl,restrictedQuotientEmb H h.2.1 A_dom mv
    (prefixMeet G (subSup ha h.1 vT) A_dom) (legalMeet L ht D_dom)
    (fun _ _ _ _ _ _ xu yv => (pullbackMeet h ht vT xu yv).symm)⟩

end IU4102.Native
