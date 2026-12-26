import IU4101Canon
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4101
open IU4102 IU4103 IU4103.Form
universe u
variable {V : Type u} [Membership V V]

def Copies (Q a b Z f : V) := ∃ z A, z ∈ Z ∧
  (∀ x, x ∈ A ↔ row Q a x ∧ val f x z) ∧ emb (row Q b) (el A)

def AtCut (Q P a j : V) := cls (row Q a) (meet P j)

theorem cutGraph (H : ZF V) {Q a P j : V} (G : PrefixGeometry Q a P)
    (ha : ord a) (ja : le j a) (dom : internal (row Q a)) :
    ∃ q, graph q (row Q a) (AtCut Q P a j) ∧ onto q (AtCut Q P a j) ∧
      ∀ x y, row Q a x → row Q a y → (kernel q x y ↔ meet P j x y) := by
  obtain ⟨D,hD⟩ := dom
  have e : row Q a = el D := funext fun x => propext (hD x).symm
  obtain ⟨q,g,s,k,_⟩ := classGraph H (D := D) (P := P) (j := j)
    (fun x hx i hi => G.refl i (subOfLe ha ja _ hi) x ((hD x).mp hx))
    (fun x y _ _ h i hi => G.symm i (subOfLe ha ja _ hi) x y (h i hi))
    (fun x y z _ _ _ h m i hi => G.trans i (subOfLe ha ja _ hi) x y z (h i hi) (m i hi))
  unfold AtCut
  rw [e]
  exact ⟨q,g,s,k⟩

theorem cutInternal (H : ZF V) {Q a P j : V} (G : PrefixGeometry Q a P)
    (ha : ord a) (ja : le j a) (dom : internal (row Q a)) :
    internal (AtCut Q P a j) := by
  obtain ⟨q,g,s,_⟩ := cutGraph H G ha ja dom
  obtain ⟨D,d⟩ := dom
  obtain ⟨u,h⟩ := H.2.2.2.2.2.1 D
  obtain ⟨v,k⟩ := sep H u (fun x => ∃ y, val q y x)
    (ex (valF 2 0 1)) (fun _ => q) (by intro; simp only [exS,valS,push])
  refine ⟨v,fun x => (k x).trans ⟨fun ⟨_,_,l⟩ => (typed g l).2,fun hx => ?_⟩⟩
  refine ⟨(h x).mpr ?_,s x hx⟩
  obtain ⟨_,_,c⟩ := hx
  exact fun y hy => (d y).mpr (((c y).mp hy).1)

theorem cutInTarget (H : ZF V) {Q a P j Z f : V} (G : PrefixGeometry Q a P)
    (ha : ord a) (ja : le j a) (dom : internal (row Q a))
    (gf : graph f (row Q a) (el Z)) (cut : Canonical Q P a f j)
    (lower : emb (row Q j) (AtCut Q P a j)) : emb (row Q j) (el Z) := by
  obtain ⟨m,gm,_,c⟩ := cut
  obtain ⟨p,gp,sp,kp⟩ := cutGraph H G ha ja dom
  obtain ⟨u,gu,e⟩ := chain H gm gf
  have eq (x y : V) (hx : row Q a x) (hy : row Q a y) :
      kernel p x y ↔ kernel u x y := by
    obtain ⟨v,xv⟩ := total gm hx
    obtain ⟨w,yw⟩ := total gm hy
    obtain ⟨z,vz⟩ := total gf (typed gm xv).2
    obtain ⟨t,wt⟩ := total gf (typed gm yw).2
    exact (kp x y hx hy).trans ((c x y v w xv yw).symm.trans ((kerEq gf vz wt).trans
      (kerEq gu ((e x z).mpr ⟨v,xv,vz⟩) ((e y t).mpr ⟨w,yw,wt⟩)).symm))
  obtain ⟨d,gd,ed⟩ := descend H (cutInternal H G ha ja dom) gp sp gu (by
    rintro x y ⟨z,l,r⟩
    exact (eq x y (typed gp l).1 (typed gp r).1).mp ⟨z,l,r⟩)
  apply compose H lower
  refine ⟨d,gd,?_⟩
  intro A B z h k
  obtain ⟨x,l,s⟩ := (ed A z).mp h
  obtain ⟨y,r,t⟩ := (ed B z).mp k
  exact (kerEq gp l r).mp ((eq x y (typed gp l).1 (typed gp r).1).mpr ⟨z,s,t⟩)

theorem cutInFiber (H : ZF V) {Q a P j b Z f : V} (dom : internal (row Q a))
    (gf : graph f (row Q a) (el Z)) (cut : Canonical Q P a f j)
    {A : V} (cl : AtCut Q P a j A) (lower : emb (row Q b) (el A)) :
    Copies Q a b Z f := by
  obtain ⟨m,gm,im,c⟩ := cut
  obtain ⟨x,hx,ca⟩ := cl
  obtain ⟨u,xu⟩ := total gm hx
  obtain ⟨z,uz⟩ := total gf (typed gm xu).2
  obtain ⟨D,hD⟩ := dom
  obtain ⟨B,hB⟩ := fiberSet H D f z
  have eq (y : V) : y ∈ B ↔ row Q a y ∧ val f y z :=
    (hB y).trans (and_congr_left fun _ => hD y)
  obtain ⟨r,gr,e⟩ := restrictGraph (C := el A) (D := el B) H gm ⟨A,fun _ => Iff.rfl⟩
    (fun y hy => ((ca y).mp hy).1) (by
      intro y v hy yv
      obtain ⟨t,l,k⟩ := (c x y u v xu yv).mpr (((ca y).mp hy).2)
      exact (eq v).mpr ⟨(typed gm yv).2,(unique gf l uz) ▸ k⟩)
  exact ⟨z,B,(typed gf uz).2,eq,compose H lower ⟨r,gr,fun y v t l k =>
    im y v t ((e y t).mp l).2 ((e v t).mp k).2⟩⟩

theorem leOrd {a j : V} (ha : ord a) (ja : le j a) : ord j := by
  rcases ja with m|m
  · exact ⟨ha.2 _ m,fun k l => ha.2 k (ha.1 _ m k l)⟩
  · exact m.symm ▸ ha

theorem baseTail (H : ZF V) {z : V} (h : void z) (j : V) (o : ord j) :
    tail z j j := by
  obtain ⟨f,g,e⟩ := idGraph (A := el j) (B := fun x => x ∈ j ∧ x ∉ z)
    H ⟨j,fun _ => Iff.rfl⟩ (fun x hx => ⟨hx,h x⟩)
  refine ⟨o,f,g,fun x hx _ => ⟨x,(e x x).mpr ⟨hx,rfl⟩⟩,?_⟩
  intro i k u v m n
  rw [((e i u).mp m).2,((e k v).mp n).2]

/-- Q_a → Q_j with exactly the prescribed kernel, via the existing
interval upper bound for the unique zero-prefix class. -/
theorem project (H : ZF V) {w a L C E Q P j : V} (hw : omega w)
    (tw : tower w a L C E Q) (ha : ord a) (ja : le j a)
    (G : PrefixGeometry Q a P) (inh : ∃ x, row Q a x) :
    ∃ p, graph p (row Q a) (row Q j) ∧
    ∀ x y, row Q a x → row Q a y → (kernel p x y ↔ meet P j x y) := by
  have dom := rowSet tw.2.2.1 (show le a a from .inr rfl)
  obtain ⟨x,hx⟩ := inh
  obtain ⟨z,_,hz⟩ := hw.1.1
  obtain ⟨D,d⟩ := dom
  have od : ord z := ⟨fun i hi => (hz i hi).elim,fun i hi => (hz i hi).elim⟩
  have cl : cls (row Q a) (meet P z) D :=
    ⟨x,hx,fun y => (d y).trans ⟨fun m => ⟨m,fun i hi => (hz i hi).elim⟩,And.left⟩⟩
  have upper := intervalUpper H ha tw G od (leOrd ha ja)
    (fun i hi => (hz i hi).elim) (subOfLe ha ja) (baseTail H hz j (leOrd ha ja)) cl
  have de : el D = row Q a := funext fun i => propext (d i)
  rw [de] at upper
  obtain ⟨g,gg,ig⟩ := upper
  obtain ⟨q,gq,_,kq⟩ := cutGraph H G ha ja ⟨D,d⟩
  obtain ⟨p,gp,e⟩ := chain H gq gg
  refine ⟨p,gp,?_⟩
  intro u v hu hv
  refine Iff.trans ?_ (kq u v hu hv)
  constructor
  · rintro ⟨r,l,m⟩
    obtain ⟨A,s,b⟩ := (e u r).mp l
    obtain ⟨D',t,c⟩ := (e v r).mp m
    exact ⟨A,s,(ig D' A r c b) ▸ t⟩
  · rintro ⟨A,s,t⟩
    obtain ⟨r,b⟩ := total gg (typed gq s).2
    exact ⟨r,(e u r).mpr ⟨A,s,b⟩,(e v r).mpr ⟨A,t,b⟩⟩

theorem avoidingMap (H : ZF V) {w a L C E Q P t d Z : V} (hw : omega w)
    (tw : tower w a L C E Q) (ha : ord a) (ta : le t a)
    (G : PrefixGeometry Q a P) (inh : ∃ x, row Q a x)
    (td : tail t a d) (inc : emb (row Q t) (el Z)) :
    ∃ f, graph f (row Q a) (el Z) ∧
      (∀ z, ∃ A : V, ∀ x, x ∈ A ↔ row Q a x ∧ val f x z) ∧
      ∀ z A : V, (∀ x, x ∈ A ↔ row Q a x ∧ val f x z) → emb (el A) (row Q d) := by
  obtain ⟨p,gp,kp⟩ := project H hw tw ha ta G inh
  obtain ⟨g,gg,ig⟩ := inc
  obtain ⟨f,gf,e⟩ := chain H gp gg
  refine ⟨f,gf,?_,?_⟩
  · intro z
    obtain ⟨D,hD⟩ := graphDomain H gf
    obtain ⟨A,hA⟩ := fiberSet H D f z
    exact ⟨A,fun x => (hA x).trans (and_congr_left fun _ => hD x)⟩
  · intro z A hA
    by_cases empty : void A
    · exact incl (A := el A) H ⟨A,fun _ => Iff.rfl⟩ (fun x hx => (empty x hx).elim)
    obtain ⟨x,hx⟩ := Classical.byContradiction
      (fun h : ¬ ∃ x, x ∈ A => empty fun y hy => h ⟨y,hy⟩)
    obtain ⟨dx,xz⟩ := (hA x).mp hx
    obtain ⟨i,xi,iz⟩ := (e x z).mp xz
    have cl : cls (row Q a) (meet P t) A := by
      refine ⟨x,dx,fun y => (hA y).trans (and_congr_right fun dy => ?_)⟩
      refine Iff.trans ?_ (kp x y dx dy)
      constructor
      · intro yz
        obtain ⟨j,yj,jz⟩ := (e y z).mp yz
        exact ⟨i,xi,(ig j i z jz iz) ▸ yj⟩
      · rintro ⟨j,xj,yj⟩
        exact (e y z).mpr ⟨i,(unique gp xj xi) ▸ yj,iz⟩
    exact compose H (topEmbedding H G cl)
      (intervalUpper H ha tw G (leOrd ha ta) ha (subOfLe ha ta) (fun _ k => k) td cl)
end IU4101
