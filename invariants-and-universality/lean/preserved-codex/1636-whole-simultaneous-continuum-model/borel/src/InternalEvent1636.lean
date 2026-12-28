import RelativeCore1636
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
noncomputable section
namespace IU1636.Relative
open IU16410 (ZFCModel ordered_inj)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing
open IU16410.Construct (join join_iff join_bound collect collect_df collect_iff)
open IU1634 IU1634.Native IU1634.Native.Lock IU1634.Native.Canvas
open IU1634.Native.Canvas.System
open IU1634.Native.Face (totalize)
variable {V : ZFCModel.{0}} {P Q : Poset V} {G : Set V.obj}
  {X Y Z A B C D S T R k K o p q r a b f l i j x y t : V.obj}
namespace BorelHosts
open IU1634.Native.Palette (pair_of)
open Syntax.LMSW (Square Algebra ClosedSet agrees)
variable {U W F L M H : V.obj}

structure Family (V : ZFCModel.{0}) (Z C : V.obj) : Prop where
  sub : V.sub C (V.power Z)
  inhabited : ∃ A, V.mem A C
  neg : ∀ A, V.mem A C → ∃ B, V.mem B C ∧ ∀ t, V.mem t Z → (V.mem t B ↔ ¬V.mem t A)
  union : ∀ S, V.Map S V.omega C → ∃ A, V.mem A C ∧ ∀ t, V.mem t Z →
    (V.mem t A ↔ ∃ i, V.mem i V.omega ∧ V.mem t (V.app S i))

def Event (V : ZFCModel.{0}) (Z C : V.obj) (P : V.obj → Prop) :=
  ∃ A, V.mem A C ∧ ∀ t, V.mem t Z → (V.mem t A ↔ P t)

variable {P₁ P₂ : V.obj → Prop}

theorem Event.congr (e : Event V Z C P₁) (w : ∀ t, V.mem t Z → (P₁ t ↔ P₂ t)) :
    Event V Z C P₂ := by
  obtain ⟨A,h,b⟩ := e
  exact ⟨A,h,fun t ht => (b t ht).trans (w t ht)⟩

theorem Family.negate (c : Family V Z C) (e : Event V Z C P₁) :
    Event V Z C (fun t => ¬ P₁ t) := by
  obtain ⟨A,h,b⟩ := e
  obtain ⟨B,k,r⟩ := c.neg A h
  exact ⟨B,k,fun t ht => (r t ht).trans (not_congr (b t ht))⟩

theorem Family.either (c : Family V Z C) (e : Event V Z C P₁) (u : Event V Z C P₂) :
    Event V Z C (fun t => P₁ t ∨ P₂ t) := by
  obtain ⟨A,h,b⟩ := e
  obtain ⟨B,k,r⟩ := u
  obtain ⟨D,d⟩ := V.defineRel V.omega C
    (fun n x => (n = V.empty ∧ x = A) ∨ (¬ n = V.empty ∧ x = B)) (by cells1634)
  obtain ⟨F,m,w⟩ := select d (by
    intro n _
    by_cases hn : n = V.empty
    · exact ⟨_,h,.inl ⟨hn,rfl⟩⟩
    exact ⟨_,k,.inr ⟨hn,rfl⟩⟩)
  obtain ⟨U,i,p⟩ := c.union _ m
  refine ⟨U,i,fun t ht => (p _ ht).trans ?_⟩
  constructor
  · rintro ⟨n,hn,a⟩
    rcases w _ hn with ⟨_,j⟩|⟨_,j⟩
    · exact .inl ((b _ ht).mp (j ▸ a))
    exact .inr ((r _ ht).mp (j ▸ a))
  have z := V.laws.infinity.1.1
  have one := V.laws.infinity.1.2 _ z
  rintro (a|a)
  · have g := ((w _ z).resolve_right (fun t => t.1 rfl)).2
    exact ⟨_,z,g.symm ▸ (b _ ht).mpr a⟩
  have ne : ¬V.succ V.empty = V.empty := by
    intro g
    exact V.laws.empty_spec _ (g ▸ (V.mem_succ V.empty V.empty).mpr (.inr rfl))
  have g := ((w _ one).resolve_left (fun t => ne t.1)).2
  exact ⟨_,one,g.symm ▸ (r _ ht).mpr a⟩

theorem Family.both (c : Family V Z C) (e : Event V Z C P₁) (u : Event V Z C P₂) :
    Event V Z C (fun t => P₁ t ∧ P₂ t) :=
  (c.negate (c.either (c.negate e) (c.negate u))).congr (fun _ _ => by tauto)

theorem Family.none (c : Family V Z C) : Event V Z C (fun _ => False) := by
  obtain ⟨A,h⟩ := c.inhabited
  have e : Event V Z C (fun t => V.mem t A) := ⟨A,h,fun _ _ => Iff.rfl⟩
  exact (c.both e (c.negate e)).congr (fun _ _ => by tauto)

end BorelHosts
end IU1636.Relative
