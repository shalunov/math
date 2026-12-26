import IU4102CodeLift
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

theorem subOneCases (H : ZF V) {z a u : V} (hz : void z) (one : succ z a)
    (ua : sub u a) : u = z ∨ u = a := by
  have elem (x : V) (h : x ∈ a) : x = z := ((one x).mp h).elim (fun e => (hz x e).elim) id
  by_cases h : z ∈ u
  · exact .inr (ext H fun x => ⟨ua x,fun xa => (elem x xa).symm ▸ h⟩)
  · exact .inl (ext H fun x =>
      ⟨fun xu => (h (elem x (ua x xu) ▸ xu)).elim,fun xz => (hz x xz).elim⟩)

theorem invertInternal (H : ZF V) {A B : V → Prop} {f : V}
    (g : graph f A B) (s : onto f B) (i : inj f) (d : internal B) :
    ∃ r, graph r B A ∧ inj r ∧ ∀ x y, val r x y ↔ val f y x := by
  obtain ⟨r,gr,e⟩ := makeGraph (A := B) (B := A) H d (fun y x => val f x y)
    (ex (both (pairF 1 2 0) (valF 3 0 2))) (fun _ => f)
    (by intros; simp only [exS,andS,pairS,valS,push])
    (fun _ _ _ h => (typed g h).1) (by
      intro y hy
      obtain ⟨x,hx⟩ := s y hy
      exact ⟨x,fun z => ⟨fun h => i z x y h hx,fun h => h.symm ▸ hx⟩⟩)
  have eq (x y : V) : val r x y ↔ val f y x :=
    (e x y).trans (and_iff_right_of_imp fun h => (typed g h).2)
  exact ⟨r,gr,fun x y z hx hy => unique g ((eq x z).mp hx) ((eq y z).mp hy),eq⟩

theorem topClassEquiv (H : ZF V) {Q a P A : V} (_ha : ord a) (G : PrefixBase Q a P)
    (d : ∀ x, x ∈ A → row Q a x) :
    emb (el A) (cls (el A) (meet P a)) ∧ emb (cls (el A) (meet P a)) (el A) := by
  obtain ⟨f,g,s,k,_⟩ := classGraph (D := A) (P := P) (j := a) H
    (fun x hx i hi => G.refl i hi x (d x hx))
    (fun x y _ _ h i hi => G.symm i hi x y (h i hi))
    (fun x y z _ _ _ h l i hi => G.trans i hi x y z (h i hi) (l i hi))
  have i : inj f := by
    intro x y c xc yc
    have dx := (typed g xc).1
    have dy := (typed g yc).1
    exact G.top x y (d x dx) (d y dy) ((k x y dx dy).mp ⟨c,xc,yc⟩)
  obtain ⟨r,gr,ir,_⟩ := invertInternal H g s i (diagramClassSet H g s)
  exact ⟨⟨f,g,i⟩,⟨r,gr,ir⟩⟩

/-- Actual whole-class forward bound at height one. There is precisely
one forward interval and its observed equivalence is literal equality
on the full one-rank diagram quotient, including repeated rosters. -/
theorem heightOneForward (H : ZF V) {Q a P z : V} (ha : ord a) (hz : void z)
    (one : succ z a) (G : PrefixBase Q a P) : PrefixGeometry Q a P := by
  apply G.withForward
  intro u v d _ _ ua va notvu tail' A hA
  rcases subOneCases H hz one ua with e|e
  · subst u
    rcases subOneCases H hz one va with e|e
    · subst v
      exact (notvu fun _ h => h).elim
    · subst v
      have er := tailUnique H tail' (baseTail H hz a ha)
      subst d
      obtain ⟨x,_,a'⟩ := hA
      have d (x' : V) (h : x' ∈ A) := ((a' x').mp h).1
      exact compose H (topClassEquiv H ha G d).2 (incl H ⟨A,fun _ => Iff.rfl⟩ d)
  · subst u
    exact (notvu va).elim

theorem prefixClassExists (H : ZF V) {Q a P u : V} (_G : PrefixBase Q a P)
    (_ua : sub u a) (d : internal (row Q a)) (inh : ∃ x, row Q a x) :
    ∃ A, cls (row Q a) (meet P u) A := by
  obtain ⟨D,hD⟩ := d
  obtain ⟨x,xq⟩ := inh
  obtain ⟨A,hA⟩ := sep H D (meet P u x) (meetF 1 2 3 0) (push P (push u fun _ => x))
    (by intro; simp only [meetS,push])
  exact ⟨A,x,xq,fun y => (hA y).trans (and_congr_left fun _ => hD y)⟩

theorem heightOneAttained (H : ZF V) {w a L C E Q P z : V}
    (hw : omega w) (ha : ord a) (hz : void z) (one : succ z a)
    (lad : ladder w a L) (t : tower w a L C E Q) (G : PrefixBase Q a P) :
    Attained Q P a := by
  have za : le z a := .inl ((one z).mpr (.inr rfl))
  have pa : ¬ void a := fun h => h z ((one z).mpr (.inr rfl))
  have dom := rowSet t.2.2.1 (show le a a from .inr rfl)
  obtain ⟨x,xC⟩ := towerOccupied H hw ha lad t a (.inr rfl)
  obtain ⟨g,gg,_,_,_⟩ := quotientMap H t lad ha (.inr rfl) pa
  obtain ⟨o,xo⟩ := total gg xC
  have oq := (typed gg xo).2
  have geometry := heightOneForward H ha hz one G
  intro u v d uv va td
  have us : sub u a := fun k h => subOfLe ha va k (subOfLe (leOrd ha va) uv k h)
  have vs : sub v a := subOfLe ha va
  by_cases h : u = z ∧ v = a
  · obtain ⟨uz,va'⟩ := h
    subst u
    subst v
    have ed := tailUnique H td (baseTail H hz a ha)
    subst d
    obtain ⟨A,a'⟩ := dom
    have aC : cls (row Q a) (meet P z) A :=
      ⟨o,oq,fun y => (a' y).trans ⟨fun h' => ⟨h',fun j hj => (hz j hj).elim⟩,And.left⟩⟩
    have eq : el A = row Q a := funext fun y => propext (a' y)
    exact ⟨A,aC,eq ▸ (topClassEquiv H ha G (fun y h' => (a' y).mp h')).1⟩
  · have cutEq : u = v := by
      rcases subOneCases H hz one us with eu|eu <;> rcases subOneCases H hz one vs with ev|ev
      · exact eu.trans ev.symm
      · exact (h ⟨eu,ev⟩).elim
      · subst u
        subst v
        exact uv.elim (fun e => (hz a e).elim) id
      · exact eu.trans ev.symm
    subst v
    have ed := reverseTail (fun _ x => x) td
    have dz : d = z := ext H fun x => ⟨fun h' => (ed x h').elim,fun h' => (hz x h').elim⟩
    subst d
    obtain ⟨A,aC⟩ := prefixClassExists H G us dom ⟨o,oq⟩
    have ac := aC
    obtain ⟨x',xq,r⟩ := ac
    have xa := (r x').mpr ⟨xq,fun i hi => G.refl i (us i hi) x' xq⟩
    have av (x : V) (h' : x ∈ A) := ((r x).mp h').1
    have eq := prefixMeet geometry us av
    obtain ⟨p',gp,_,_,_⟩ := classGraph H eq.1 eq.2.1 eq.2.2
    obtain ⟨q',xq'⟩ := total gp xa
    have zr := zeroRow H t za hz
    exact ⟨A,aC,singletonEmb H (fun x h' => (zr x).mp h') ((zr z).mpr rfl) (typed gp xq').2⟩

end IU4102.Native
