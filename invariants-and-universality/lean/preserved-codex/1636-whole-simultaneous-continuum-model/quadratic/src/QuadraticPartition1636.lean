import QuadraticMixed1636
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
namespace Interval
open IU1634.Native.Palette (pair_of)
open Face (Within)
variable {U W F L M H I J E N u w z n m d e : V.obj}
namespace Quadratic
open Interpolation
open Multiplication Language Expansion
open IU16410 (Sets)
open scoped Classical
variable {μ ν : V.obj → V.obj → V.obj → V.obj} {v : V.obj}
variable {s : Scalars V} {P Q T' : Space s} {ρ σ : V.obj → V.obj → Prop}
  {u' v' w' : V.obj} {𝒳 : Type} {𝒞 : V.Ctx 𝒳}
variable {g : V.obj}
variable {α β : V.obj → V.obj} {γ : V.obj → V.obj → V.obj}
variable {δ : V.obj → V.obj → V.obj} {β' : V.obj → V.obj}
variable {C' : Layout P X Y}
variable {R' : Free P}

theorem pair_swap (V : ZFCModel.{0}) (a b : V.obj) : V.pair a b = V.pair b a := by
  apply V.laws.ext
  intro x
  rw [V.laws.pair_spec,V.laws.pair_spec,or_comm]

theorem unordered_eq : V.pair i j = V.pair k l ↔ (i = k ∧ j = l) ∨ (i = l ∧ j = k) := by
  constructor
  · intro e
    have p (z) : z = i ∨ z = j ↔ z = k ∨ z = l := by
      rw [←V.laws.pair_spec,←V.laws.pair_spec,e]
    rcases (p i).mp (.inl rfl) with u|u <;> rcases (p j).mp (.inr rfl) with v|v
    · rcases (p l).mpr (.inr rfl) with w|w
      · exact .inr ⟨w.symm,v⟩
      exact .inl ⟨u,w.symm⟩
    · exact .inl ⟨u,v⟩
    · exact .inr ⟨u,v⟩
    rcases (p k).mpr (.inl rfl) with w|w
    · exact .inl ⟨w.symm,v⟩
    exact .inr ⟨u,w.symm⟩
  rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
  · rfl
  exact pair_swap _ _ _

namespace Free
variable (R' : Free P)
def bucket (i : V.obj) := R'.D.split (fun x => V.ordered V.empty x)
  (fun z => V.ordered V.one (V.pair (π₀ V z) (π₁ V z))) i

theorem bucketDF : InternalFn V R'.bucket :=
  R'.D.splitDF (α:=fun x => V.ordered V.empty x) (β:=fun z => V.ordered V.one (V.pair (π₀ V z) (π₁ V z))) (fun a => (DF.const _ _).ordered a) fun a =>
    (DF.const _ _).ordered ((fieldDF _ false a).pair (fieldDF _ true a))

structure Partition (B : V.obj) : Prop where
  var : ∀ ⦃i⦄, V.mem i V.omega → V.ev B (R'.D.idx.lin i) = V.ordered V.empty i
  prod : ∀ ⦃i j⦄, V.mem i V.omega → V.mem j V.omega →
    V.ev B (R'.slot i j) = V.ordered V.one (V.pair i j)

theorem partition : ∃ B, R'.Partition B := by
  obtain ⟨Y,h,_⟩ := image_family R'.bucketDF R'.D.idx.I
  obtain ⟨B,_,r⟩ := V.func R'.D.idx.I Y _ (R'.bucketDF (DF.input V))
    (fun i t => (h _).mpr ⟨i,t,rfl⟩)
  refine ⟨B,?_,?_⟩
  · intro i m
    rw [r _ (R'.D.idx.first m),bucket,R'.D.split_left _ _ m]
  intro i j m n
  rw [r _ (R'.slot_mem m n),bucket,slot,R'.D.split_right _ _ (pair_mem m n)]
  simp only [π₀_pair,π₁_pair]

variable {R'}
theorem Partition.lone (t : R'.Partition B) (m : V.mem i V.omega) (a : V.mem j R'.D.idx.I)
    (e : V.ev B j = V.ev B (R'.D.idx.lin i)) : j = R'.D.idx.lin i := by
  rcases R'.D.idx.cases a with ⟨x,g,rfl⟩|⟨y,g,rfl⟩
  · rw [t.var g,t.var m] at e
    exact congrArg _ (ordered_inj (M:=V) e).2
  obtain ⟨x,y,k,l,rfl⟩ := (cross_spec _ _ _ _).mp g
  change V.ev B (R'.slot x y) = _ at e
  rw [t.prod k l,t.var m] at e
  exact (Equations.tags_ne V (ordered_inj (M:=V) e).1.symm).elim

theorem Partition.products (t : R'.Partition B) (a : V.mem i V.omega) (b : V.mem j V.omega)
    (m : V.mem k R'.D.idx.I) :
    V.ev B k = V.ev B (R'.slot i j) ↔ k = R'.slot i j ∨ k = R'.slot j i := by
  constructor
  · intro e
    rcases R'.D.idx.cases m with ⟨x,g,rfl⟩|⟨y,g,rfl⟩
    · rw [t.var g,t.prod a b] at e
      exact (Equations.tags_ne V (ordered_inj (M:=V) e).1).elim
    obtain ⟨x,y,u,v,rfl⟩ := (cross_spec _ _ _ _).mp g
    change V.ev B (R'.slot x y) = _ at e
    rw [t.prod u v,t.prod a b] at e
    exact (or_congr (R'.slot_eq u v a b) (R'.slot_eq u v b a)).mpr
      (unordered_eq.mp (ordered_inj (M:=V) e).2)
  rintro (rfl|rfl)
  · rfl
  rw [t.prod a b,t.prod b a,pair_swap V i j]
end Free

end Quadratic
end Interval
end IU1636.Relative
