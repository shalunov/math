import IU4102PrefixPullback
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

def EquivOnSet (A : V) (R : V → V → Prop) : Prop :=
  (∀ x, x ∈ A → R x x) ∧
  (∀ x y, x ∈ A → y ∈ A → R x y → R y x) ∧
  ∀ x y z, x ∈ A → y ∈ A → z ∈ A → R x y → R y z → R x z

theorem internalClassSet (H : ZF V) {A P S : V}
    (E : EquivOnSet A (meet P S)) : internal (cls (el A) (meet P S)) := by
  obtain ⟨g,gg,onto',_,_⟩ := classGraph H E.1 E.2.1 E.2.2
  obtain ⟨D,d⟩ := rangeSetExists H g
  refine ⟨D,fun y => (((d D).mpr rfl) y).trans ⟨?_,?_⟩⟩
  · rintro ⟨x,v⟩
    exact (typed gg v).2
  · intro cy
    exact onto' y cy

/-- A bijection of the actual point sets that preserves and reflects
a relation gives an injection of the actual quotient classes.
The output is constructed by descent, not by selecting representatives. -/
theorem classEmbAlongBijection (H : ZF V) {A B f P Q S T : V}
    (r : EquivOnSet A (meet P S)) (s : EquivOnSet B (meet Q T))
    (f' : ModelBijection (el A) (el B) f)
    (exactRel : ∀ x y u v, val f x u → val f y v → (meet P S x y ↔ meet Q T u v)) :
    emb (cls (el A) (meet P S)) (cls (el B) (meet Q T)) := by
  obtain ⟨p,gp,op,ep,_⟩ := classGraph H r.1 r.2.1 r.2.2
  obtain ⟨q,gq,_,eq,_⟩ := classGraph H s.1 s.2.1 s.2.2
  obtain ⟨m,gm,em⟩ := chain H f'.graph gq
  have compare (x y : V) (ax : x ∈ A) (ay : y ∈ A) :
      kernel m x y ↔ kernel p x y := by
    obtain ⟨u,xu⟩ := total f'.graph ax
    obtain ⟨v,yv⟩ := total f'.graph ay
    have sub' : kernel m x y ↔ kernel q u v := by
      constructor
      · rintro ⟨z,xz,yz⟩
        obtain ⟨u',xu',uz⟩ := (em x z).mp xz
        obtain ⟨v',yv',vz⟩ := (em y z).mp yz
        exact ⟨z,(unique f'.graph xu' xu) ▸ uz,(unique f'.graph yv' yv) ▸ vz⟩
      · rintro ⟨z,uz,vz⟩
        exact ⟨z,(em x z).mpr ⟨u,xu,uz⟩,(em y z).mpr ⟨v,yv,vz⟩⟩
    exact sub'.trans ((eq u v (typed f'.graph xu).2 (typed f'.graph yv).2).trans
      ((exactRel x y u v xu yv).symm.trans (ep x y ax ay).symm))
  obtain ⟨F',gF,eF⟩ := descend H (internalClassSet H r) gp op gm (by
    rintro x y ⟨z,xz,yz⟩
    exact (compare x y (typed gp xz).1 (typed gp yz).1).mpr ⟨z,xz,yz⟩)
  refine ⟨F',gF,?_⟩
  intro X Y Z xz yz
  obtain ⟨x,xX,xz⟩ := (eF X Z).mp xz
  obtain ⟨y,yY,yz⟩ := (eF Y Z).mp yz
  exact (kerEq gp xX yY).mp ((compare x y (typed gp xX).1 (typed gp yY).1).mp ⟨Z,xz,yz⟩)

theorem actualImageClass (H : ZF V) {A f : V} {X Y : V → Prop} {R S : V → V → Prop}
    (Y' : internal Y) (bijection : ModelBijection X Y f)
    (eqv : ∀ x y u v, val f x u → val f y v → (R x y ↔ S u v))
    (clsA : cls X R A) :
    ∃ B g, cls Y S B ∧ ModelBijection (el A) (el B) g ∧
      ∀ x y, val g x y ↔ x ∈ A ∧ val f x y := by
  obtain ⟨U,uU⟩ := Y'
  obtain ⟨B,eB⟩ := sep H U (fun y => ∃ x, x ∈ A ∧ val f x y)
    (ex (both (.mem 0 2) (valF 3 0 1))) (push A fun _ => f) (by intros; simp only [exS,andS,sat,valS,push])
  have img (y : V) : y ∈ B ↔ ∃ x, x ∈ A ∧ val f x y :=
    (eB y).trans (and_iff_right_of_imp fun ⟨_,_,xy⟩ => (uU y).mpr (typed bijection.graph xy).2)
  obtain ⟨x,cx,eA⟩ := clsA
  obtain ⟨y,xy⟩ := total bijection.graph cx
  have clB : cls Y S B := by
    refine ⟨y,(typed bijection.graph xy).2,?_⟩
    intro v
    refine (img v).trans ⟨?_,?_⟩
    · rintro ⟨u,ua,uv⟩
      exact ⟨(typed bijection.graph uv).2,(eqv x u y v xy uv).mp ((eA u).mp ua).2⟩
    · rintro ⟨vy,sv⟩
      obtain ⟨u,uv⟩ := bijection.onto v vy
      exact ⟨u,(eA u).mpr ⟨(typed bijection.graph uv).1,(eqv x u y v xy uv).mpr sv⟩,uv⟩
  obtain ⟨g,gg,eg⟩ := restrictGraph H bijection.graph ⟨A,fun _ => Iff.rfl⟩
    (fun u ua => ((eA u).mp ua).1) (fun u v ua uv => (img v).mpr ⟨u,ua,uv⟩)
  exact ⟨B,g,clB,⟨gg,fun u v r ug vg => bijection.inj u v r ((eg u r).mp ug).2 ((eg v r).mp vg).2,
    fun v vb => by obtain ⟨u,ua,uv⟩ := (img v).mp vb; exact ⟨u,(eg u v).mpr ⟨ua,uv⟩⟩⟩,eg⟩

end IU4102.Native
