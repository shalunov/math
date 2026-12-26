import IU4101Mono
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4101
open IU4102 IU4103 IU4103.Form
universe u
variable {V : Type u} [Membership V V]

/-- R is the raw rank comparison family. P is its transport to Q_a.
All presentation data are parameters, including the quotient graph p.
This condition alone does not construct the printed diagram space. -/
structure Presentation (w X B R a Q P p : V) : Prop where
  basis : Basic w X B
  ranks : fam R (el a)
  quotient : graph p (el X) (row Q a)
  surj : onto p (row Q a)
  agree : ∀ j, le j a → ∀ x y u v, val p x u → val p y v →
    (meet R j x y ↔ meet P j u v)

def rawClass (X R a x A : V) := ∀ y, y ∈ A ↔ y ∈ X ∧ meet R a x y

def MapList (X R a θ F : V) := fam F (el θ) ∧
  ∀ i f, val F i f → fam f (cls (el X) (meet R a))

def Common (w X B R a θ F : V) :=
  ∃ r j, graph r (el X) (el X) ∧ Borel w B B r ∧
    graph j (el θ) (fun k => le k a) ∧
    (∀ x y u v, val r x u → val r y v → (meet R a x y ↔ meet R a u v)) ∧
    ∀ i f k x y u v A D, val F i f → val j i k → val r x u → val r y v →
      rawClass X R a u A → rawClass X R a v D → (kernel f A D ↔ meet R k x y)

def Simultaneous (w X B R a : V) := ∀ θ F, ord θ → MapList X R a θ F →
    Common w X B R a θ F

def Canonical (Q P a f j : V) :=
  ∃ m, graph m (row Q a) (row Q a) ∧ inj m ∧
    ∀ x y u v, val m x u → val m y v → (kernel f u v ↔ meet P j x y)

theorem topKernel {w X B R a Q P p : V} (G : PrefixGeometry Q a P)
    (W : Presentation w X B R a Q P p) {x y u v : V}
    (h : val p x u) (k : val p y v) : meet R a x y ↔ u = v := by
  refine (W.agree a (.inr rfl) x y u v h k).trans ⟨G.top u v (typed W.quotient h).2
    (typed W.quotient k).2,?_⟩
  rintro rfl
  exact fun i hi => G.refl i hi u (typed W.quotient h).2

theorem diagramClasses (H : ZF V) {w X B R a Q P p : V}
    (G : PrefixGeometry Q a P) (W : Presentation w X B R a Q P p) :
    ∃ d, graph d (el X) (cls (el X) (meet R a)) ∧ onto d (cls (el X) (meet R a)) ∧
      (∀ x y, x ∈ X → y ∈ X → (kernel d x y ↔ meet R a x y)) ∧
      ∀ x A, val d x A → rawClass X R a x A := by
  apply classGraph H
  · intro x hx
    obtain ⟨u,k⟩ := total W.quotient hx
    exact (topKernel G W k k).mpr rfl
  · intro x y hx hy m
    obtain ⟨u,k⟩ := total W.quotient hx
    obtain ⟨v,l⟩ := total W.quotient hy
    exact (topKernel G W l k).mpr ((topKernel G W k l).mp m).symm
  · intro x y z hx hy hz m n
    obtain ⟨u,k⟩ := total W.quotient hx
    obtain ⟨v,l⟩ := total W.quotient hy
    obtain ⟨t,r⟩ := total W.quotient hz
    exact (topKernel G W k r).mpr
      (((topKernel G W k l).mp m).trans ((topKernel G W l r).mp n))

theorem singletonCommon (H : ZF V) {w X B R a g : V} (hw : omega w)
    (sim : Simultaneous w X B R a) (gg : fam g (cls (el X) (meet R a))) :
    ∃ r k, graph r (el X) (el X) ∧ le k a ∧
      (∀ x y u v, val r x u → val r y v → (meet R a x y ↔ meet R a u v)) ∧
      ∀ x y u v A D, val r x u → val r y v →
        rawClass X R a u A → rawClass X R a v D → (kernel g A D ↔ meet R k x y) := by
  obtain ⟨z,hz,vz⟩ := hw.1.1
  obtain ⟨o,_,s⟩ := hw.1.2 z hz
  have zo := (s z).mpr (.inr rfl)
  have ez (x : V) (h : x ∈ o) : x = z := ((s x).mp h).elim (fun m => (vz x m).elim) id
  have oo : ord o := by
    constructor
    · intro x hx y hy
      exact (vz y ((ez x hx) ▸ hy)).elim
    · intro x hx y hy
      exact (vz y ((ez x hx) ▸ hy)).elim
  obtain ⟨F,hF,e⟩ := constantGraph (A := el o) (B := fun _ => True)
    H ⟨o,fun _ => Iff.rfl⟩ (c := g) trivial
  have lists : MapList X R a o F := ⟨hF,fun i f l => ((e i f).mp l).2.symm ▸ gg⟩
  obtain ⟨r,j,gr,_,gj,sr,cs⟩ := sim o F oo lists
  obtain ⟨k,hk⟩ := total gj zo
  exact ⟨r,k,gr,(typed gj hk).2,sr,fun x y u v A D =>
    cs z g k x y u v A D ((e z g).mpr ⟨zo,rfl⟩) hk⟩

theorem canonToCut (H : ZF V) {w X B R a Q P p f Z : V} (hw : omega w)
    (G : PrefixGeometry Q a P) (W : Presentation w X B R a Q P p)
    (sim : Simultaneous w X B R a) (gf : graph f (row Q a) (el Z))
    (dom : internal (row Q a)) : ∃ j, le j a ∧ Canonical Q P a f j := by
  obtain ⟨d,gd,sd,kd,ed⟩ := diagramClasses H G W
  obtain ⟨h,gh,eh⟩ := chain H W.quotient gf
  have hker (x y : V) (l : kernel d x y) : kernel h x y := by
    obtain ⟨A,u,v⟩ := l
    have hx := (typed gd u).1
    have hy := (typed gd v).1
    obtain ⟨i,xi⟩ := total W.quotient hx
    obtain ⟨k,yk⟩ := total W.quotient hy
    have ik := (topKernel G W xi yk).mp ((kd x y hx hy).mp ⟨A,u,v⟩)
    subst k
    obtain ⟨z,iz⟩ := total gf (typed W.quotient xi).2
    exact ⟨z,(eh x z).mpr ⟨i,xi,iz⟩,(eh y z).mpr ⟨i,yk,iz⟩⟩
  obtain ⟨g,gg,eg⟩ := descend H (by
    obtain ⟨s,hs⟩ := H.2.2.2.2.2.1 X
    obtain ⟨t,ht⟩ := sep H s (fun A => ∃ x, val d x A)
      (ex (valF 2 0 1)) (fun _ => d) (by intro; simp only [exS,valS,push])
    refine ⟨t,fun A => (ht A).trans ⟨fun ⟨_,_,l⟩ => (typed gd l).2,fun m => ?_⟩⟩
    obtain ⟨x,l⟩ := sd A m
    exact ⟨(hs A).mpr (fun y b => ((ed x A l y).mp b).1),x,l⟩) gd sd gh hker
  obtain ⟨r,k,gr,ka,sr,ck⟩ := singletonCommon H hw sim
    (retype (D := fun _ => True) gg (fun _ _ _ => trivial))
  obtain ⟨t,gt,et⟩ := chain H gr W.quotient
  have equiv (x y : V) (hx : x ∈ X) (hy : y ∈ X) :
      kernel p x y ↔ kernel t x y := by
    obtain ⟨u,xu⟩ := total gr hx
    obtain ⟨v,yv⟩ := total gr hy
    obtain ⟨i,ui⟩ := total W.quotient (typed gr xu).2
    obtain ⟨j,vj⟩ := total W.quotient (typed gr yv).2
    obtain ⟨m,xm⟩ := total W.quotient hx
    obtain ⟨n,yn⟩ := total W.quotient hy
    exact (kerEq W.quotient xm yn).trans ((topKernel G W xm yn).symm.trans
      ((sr x y u v xu yv).trans ((topKernel G W ui vj).trans
        (kerEq gt ((et x i).mpr ⟨u,xu,ui⟩) ((et y j).mpr ⟨v,yv,vj⟩)).symm)))
  obtain ⟨m,gm,em⟩ := descend H dom W.quotient W.surj gt (by
    rintro x y ⟨z,l,r'⟩
    exact (equiv x y (typed W.quotient l).1 (typed W.quotient r').1).mp ⟨z,l,r'⟩)
  refine ⟨k,ka,m,gm,?_,?_⟩
  · intro i j z l b
    obtain ⟨x,u,v⟩ := (em i z).mp l
    obtain ⟨y,u',v'⟩ := (em j z).mp b
    exact (kerEq W.quotient u u').mp ((equiv x y (typed gt v).1
      (typed gt v').1).mpr ⟨z,v,v'⟩)
  · intro i j b c l n
    obtain ⟨x,xi,xb⟩ := (em i b).mp l
    obtain ⟨y,yj,yc⟩ := (em j c).mp n
    obtain ⟨u,xu,ub⟩ := (et x b).mp xb
    obtain ⟨v,yv,vc⟩ := (et y c).mp yc
    obtain ⟨A,uA⟩ := total gd (typed gr xu).2
    obtain ⟨D,vD⟩ := total gd (typed gr yv).2
    obtain ⟨z,bz⟩ := total gf (typed W.quotient ub).2
    obtain ⟨s,cs⟩ := total gf (typed W.quotient vc).2
    have Az := (eg A z).mpr ⟨u,uA,(eh u z).mpr ⟨b,ub,bz⟩⟩
    have Ds := (eg D s).mpr ⟨v,vD,(eh v s).mpr ⟨c,vc,cs⟩⟩
    exact (kerEq gf bz cs).trans ((kerEq gg Az Ds).symm.trans
      ((ck x y u v A D xu yv (ed u A uA) (ed v D vD)).trans (W.agree k ka x y i j xi yj)))
end IU4101
