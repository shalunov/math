import IU4102CommonAgreement
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]
variable {w a X R O D U r t s J F₀ m : V}

/-- The descended graph reads precisely the actual output class for
each input class, with no simultaneous representative selection. -/
def InducedInjection (X R a s m : V) : Prop :=
  graph m (cls (el X) (meet R a)) (cls (el X) (meet R a)) ∧ inj m ∧
    ∀ x A B, x ∈ X → rawClass X R a x A → (val m A B ↔ val s x B)

theorem RecodedClasses.induced (H : ZF V) (eq : EquivOnSet X (meet R a))
    (rc : RecodedClasses w a X O R r s) :
    ∃ m, InducedInjection X R a s m := by
  obtain ⟨g,gg,onto',ker,read⟩ := classGraph H eq.1 eq.2.1 eq.2.2
  obtain ⟨m,gm,em⟩ := descend H (internalClassSet H eq) gg onto' rc.classes (by
    rintro x y ⟨A,xa,ya⟩
    have dx := (typed gg xa).1
    have dy := (typed gg ya).1
    exact (rc.kernel x y dx dy).mpr ((ker x y dx dy).mp ⟨A,xa,ya⟩))
  refine ⟨m,gm,?_,?_⟩
  · intro A B Z az bz
    obtain ⟨x,xa,xz⟩ := (em A Z).mp az
    obtain ⟨y,yb,yz⟩ := (em B Z).mp bz
    have dx := (typed gg xa).1
    have dy := (typed gg yb).1
    exact (kerEq gg xa yb).mp ((ker x y dx dy).mpr
      ((rc.kernel x y dx dy).mp ⟨Z,xz,yz⟩))
  intro x A B dx xa
  obtain ⟨C,xc⟩ := total gg dx
  have e : C = A := ext H fun y => (read x C xc y).trans (xa y).symm
  subst C
  obtain ⟨Z,xz⟩ := total rc.classes dx
  have az := (em A Z).mpr ⟨x,xc,xz⟩
  exact ⟨fun ab => (unique gm az ab) ▸ xz,fun xb => (em A B).mpr ⟨x,xc,xb⟩⟩

/-- The agreement implication, explicitly on quotient observers. -/
def PositiveImage (X R a F₀ J m : V) : Prop :=
  ∀ x y A B C D i f b, x ∈ X → y ∈ X → rawClass X R a x A → rawClass X R a y B →
    val m A C → val m B D → val F₀ i f → val J i b → meet R b x y → kernel f C D

theorem CommonAgreement.intoRange (H : ZF V)
    (eq : EquivOnSet X (meet R a))
    (_gt : graph t (el X) (cls (el X) (meet R a)))
    (rt : ∀ x Z, val t x Z → rawClass X R a x Z)
    (core : ∀ x, x ∈ D ↔ x ∈ X ∧ Passes w U x)
    (agree : CommonAgreement X R t F₀ J w U)
    (gr : graph r (el X) (el D)) (br : Borel w O O r)
    (all' : ∀ b, le b a → ∀ x y u v, val r x u → val r y v →
      (meet R b x y ↔ meet R b u v))
    {θ : V} (gj : graph J (el θ) (fun b => le b a)) :
    ∃ s m, RecodedClasses w a X O R r s ∧ InducedInjection X R a s m ∧
      PositiveImage X R a F₀ J m := by
  have gr' : graph r (el X) (el X) :=
    graphWiden gr (fun d hd => ((core d).mp hd).1)
  obtain ⟨s,rc⟩ := recodedClasses H eq gr' br (all' a (.inr rfl))
  obtain ⟨m,inj'⟩ := rc.induced H eq
  refine ⟨s,m,rc,inj',?_⟩
  intro x y A B C D i f b dx dy xa yb ac bd fi ib same
  obtain ⟨u,xu⟩ := total gr dx
  obtain ⟨v,yv⟩ := total gr dy
  obtain ⟨ux,pu⟩ := (core u).mp (typed gr xu).2
  obtain ⟨vx,pv⟩ := (core v).mp (typed gr yv).2
  obtain ⟨C',D',z,uc,vd,cz,dz⟩ :=
    agree u v ux vx pu pv i f b fi ib ((all' b (typed gj ib).2 x y u v xu yv).mp same)
  have xc := (rc.read x u C' xu).mpr (rt u C' uc)
  have yd := (rc.read y v D' yv).mpr (rt v D' vd)
  exact ⟨z,(unique rc.classes xc ((inj'.2.2 x A C dx xa).mp ac)) ▸ cz,
    (unique rc.classes yd ((inj'.2.2 y B D dy yb).mp bd)) ▸ dz⟩

#print axioms RecodedClasses.induced
#print axioms CommonAgreement.intoRange
end IU4102.Native
