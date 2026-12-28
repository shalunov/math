import NativeValuation1634
import OutcomeCodes1634

/-! Ordinary ZFC on the same six interpretations. The three fixed
higher-cardinal equations of the expanded language are separated out:
these require additional preservation arguments for the actual orders. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2600000
namespace IU1634
open IU16410 (ZFCModel Sets CountableModel)
open IU16410.CohenRealization IU11121.Forcing
namespace Syntax

def ordinaryIndex : Scheme → Prop
  | .omegaOne | .omegaTwo | .K => False
  | _ => True

def ordinary : Theory := fun p => ∃ i, ordinaryIndex i ∧ (lawCode i).test = p

structure OrdinaryZFC (M : Sets.{0}) : Prop extends Weak.Fragment M where
  power_spec : ∀ a x, M.mem x (M.power a) ↔ M.sub x a
  infinity : M.inductiveSet M.omega ∧ ∀ a, M.inductiveSet a → M.sub M.omega a
  choice : ∀ a, ∃ b, M.Ordinal b ∧ M.Equinum a b

theorem ordinary_iff (M : Sets.{0}) : Models M ordinary ↔ OrdinaryZFC M := by
  constructor
  · intro h
    have f (i) (m : ordinaryIndex i) (s : Nat → M.obj) : law i M s :=
      ((lawCode i).correct M s).mp (h _ ⟨i,m,rfl⟩ s)
    let v := fun _ : Nat => M.empty
    exact ⟨⟨⟨f .ext trivial v,f .pair trivial v,f .application trivial v⟩,f .empty trivial v,
      f .union trivial v,f .foundation trivial v,fun p => f (.separation p) trivial,
      fun p => f (.replacement p) trivial⟩,f .power trivial v,f .infinity trivial v,
      f .choice trivial v⟩
  · rintro h _ ⟨i,m,rfl⟩ s
    apply ((lawCode i).correct M s).mpr
    cases i with
    | ext => exact h.ext
    | empty => exact h.empty_spec
    | pair => exact h.pair_spec
    | union => exact h.union_spec
    | power => exact h.power_spec
    | infinity => exact h.infinity
    | foundation => exact h.foundation
    | separation p => exact h.separation p s
    | replacement p => exact h.replacement p s
    | application => exact h.application
    | choice => exact h.choice
    | omegaOne | omegaTwo | K => exact False.elim m

theorem constants_iff (M : Sets.{0}) :
    Models M zfc ↔ Models M ordinary ∧ CardinalConstantsCorrect M := by
  rw [models_zfc,ordinary_iff]
  constructor
  · exact fun h => ⟨⟨⟨⟨h.ext,h.pair_spec,h.application⟩,h.empty_spec,h.union_spec,h.foundation,
      h.separation,h.replacement⟩,h.power_spec,h.infinity,h.choice⟩,
      h.omegaOne_spec,h.omegaTwo_spec,h.K_spec⟩
  · rintro ⟨h,k⟩
    exact ⟨h.ext,h.empty_spec,h.pair_spec,h.union_spec,h.power_spec,h.infinity,h.foundation,
      h.separation,h.replacement,h.application,h.choice,k.omegaOne,k.omegaTwo,k.K⟩

end Syntax

namespace Native
variable {V : ZFCModel.{0}} {P : Poset V} {G : Set V.obj} {o : V.obj}

theorem ordinary_laws (c : Coded V P) (g : Generic P G) (h : o ∈ G) :
    Syntax.OrdinaryZFC (carrier c g o) :=
  ⟨fragment c g _ _ _ _,fun x => (power_spec c g x).choose_spec,
    infinity c g h _ _ _,choice c g h _ _ _ _⟩

structure World (c : Coded V P) (g : Generic P G) (o : V.obj) : Prop where
  through : o ∈ G
  axioms : Syntax.Models (carrier c g o) Syntax.ordinary
  allNames : Readback g
  preserves : Function.Injective (inc g o)
  transitive : ∀ x y, g.mem y (inc g o x) ↔ ∃ z, V.mem z x ∧ inc g o z = y
  ordinals : ∀ x, V.Ordinal x → (carrier c g o).Ordinal (inc g o x)
  natural : (carrier c g o).Card (inc g o V.omega)
  meets : ∀ d, (∀ p, P.valid p → ∃ q, V.mem q d ∧ Refines P q p) →
    ∃ p ∈ G, V.mem p d
  interpretation : ∃ T, NamesFilter P o T ∧
    (∀ p, g.mem (inc g o p) (g.name T) ↔ p ∈ G) ∧
    (∀ t, (carrier c g o).Val (g.name T) (inc g o t) (g.name t)) ∧
    ∀ x : g.Domain, ∃ t, (carrier c g o).Val (g.name T) (inc g o t) x

theorem world (c : Coded V P) (g : Generic P G) (h : o ∈ G) : World c g o := by
  have l := ordinary_laws c g h
  refine ⟨h,(Syntax.ordinary_iff _).mpr l,readback g,inc_injective c g h,inc_members g h,
    fun _ r => inc_ordinal c g h _ _ _ _ r,Weak.weak_omega_card l.toFragment
      (inc_ordinal c g h _ _ _ _ V.omega_ord) l.infinity,fun _ d => g.meets d,?_⟩
  obtain ⟨T,t⟩ := generic_name c o
  refine ⟨T,t,?_,literal_val c g h t,?_⟩
  · intro p
    rw [t g]
    exact ⟨fun ⟨q,hq,e⟩ => inc_injective c g h e ▸ hq,fun hp => ⟨p,hp,rfl⟩⟩
  · intro x
    obtain ⟨u,rfl⟩ := (readback g).2.1 x
    exact ⟨u,literal_val c g h t _⟩

theorem product_worlds (h : Syntax.Con Syntax.zfc) :
    ∃ M : ZFCModel.{0}, CountableModel M ∧ M.GCH ∧
      ∃ v : Scale M, ∃ D : Orders v, ∃ a : D.Choices,
        World D.ground_codes.m₂ a.stage.left M.empty ∧
        World D.ground_codes.last a.stage.right M.empty ∧
        World D.ground_codes.m₃ a.stage.full (M.ordered M.empty M.empty) ∧
        World D.ground_codes.reals a.minimal.left M.empty ∧
        World D.ground_codes.locks a.minimal.right (base M) ∧
        World D.ground_codes.plain a.minimal.full (M.ordered M.empty (base M)) := by
  obtain ⟨M,n,g,v,D,_,a,_⟩ := first_quotients h
  obtain ⟨l,r⟩ := (a.stage.factor _ _).mp a.top₃
  obtain ⟨i,j⟩ := (a.minimal.factor _ _).mp a.top₀
  exact ⟨M,n,g,v,D,a,world _ _ l,world _ _ r,world _ _ a.top₃,world _ _ i,
    world _ _ j,world _ _ a.top₀⟩

end Native
end IU1634
