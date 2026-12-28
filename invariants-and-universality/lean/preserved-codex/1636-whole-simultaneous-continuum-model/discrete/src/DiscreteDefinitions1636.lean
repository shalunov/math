import ExponentsSize1636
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
variable {U W F L M H I J E u w z n m d e : V.obj}
namespace Discrete
open Multiplication Language Expansion
open IU16410 (Sets GroupCode Point DG)
open scoped Classical
open Exponents
open BorelHosts (Family Event)
variable {G H : GroupCode V} {𝒳 : Type} {𝒞 : V.Ctx 𝒳}
variable {D' : Tree V} {T' : Circle V}
variable {g h v R' S' : V.obj}

/-- Closure under relative complement and internal countable unions on a set of samples. -/
def Sigma (V : Sets.{0}) (Z A : V.obj) :=
  V.sub A (V.power Z) ∧ (∃ U, V.mem U A) ∧
    (∀ U, V.mem U A → ∃ B, V.mem B A ∧ ∀ x, V.mem x Z → (V.mem x B ↔ ¬V.mem x U)) ∧
    ∀ S, V.Map S V.omega A → ∃ B, V.mem B A ∧ ∀ x, V.mem x Z →
      (V.mem x B ↔ ∃ i, V.mem i V.omega ∧ V.mem x (V.app S i))

theorem family (a : Sigma V.toSets Z A) : Family V Z A := ⟨a.1,a.2.1,a.2.2.1,a.2.2.2⟩

def Test (V : Sets.{0}) (Z A : V.obj) (P : V.obj → Prop) :=
  ∃ U, V.mem U A ∧ ∀ t, V.mem t Z → (V.mem t U ↔ P t)

def Bits (V : Sets.{0}) (Z A K : V.obj) (f : V.obj → V.obj) :=
  ∀ b, V.mem b K → Test V Z A (fun t => V.mem b (f t))

/-- The chart is the identity on a Borel subset of the binary cube on K.
K is a countable set of bits. -/
def Standard (V : Sets.{0}) (X K : V.obj) :=
  V.AtMost K V.omega ∧ V.sub X (V.power K) ∧
  ∀ A, Sigma V (V.power K) A → Bits V (V.power K) A K id → V.mem X A

def Unary (V : Sets.{0}) (X K F : V.obj) :=
  V.Map F X X ∧ ∀ Z A f, Sigma V Z A → V.Map f Z X → Bits V Z A K (V.app f) →
    Bits V Z A K (fun t => V.app F (V.app f t))

def PairOp (V : Sets.{0}) (X K M : V.obj) :=
  ∀ Z A f g, Sigma V Z A → V.Map f Z X → V.Map g Z X →
    Bits V Z A K (V.app f) → Bits V Z A K (V.app g) →
    Bits V Z A K (fun t => V.productAt M (V.app f t) (V.app g t))

def StandardAbelian (V : Sets.{0}) (X M o J K : V.obj) :=
  Conjugation.GroupOn V X M o J ∧
  (∀ x y, V.mem x X → V.mem y X → V.productAt M x y = V.productAt M y x) ∧
  Standard V X K ∧ Unary V X K J ∧ PairOp V X K M

theorem top (a : Family V Z A) : Event V Z A (fun _ => True) :=
  (a.negate a.none).congr (fun _ _ => by simp)

theorem constant (a : Family V Z A) (P : Prop) : Event V Z A (fun _ => P) := by
  by_cases h : P
  · exact (top a).congr (fun _ _ => by simp [h])
  exact a.none.congr (fun _ _ => by simp [h])

theorem pair_iff (f' : V.Map f I B) (a : V.mem i I) :
    V.atPair f i b ↔ V.ev f i = b := by
  rw [ev_map f' a]
  exact ⟨map_at f',fun e => e ▸ (f'.2 _ a).2⟩

theorem by_bits (s : V.sub X (V.power K)) (a : Family V (V.power K) A)
    (h : Event V (V.power K) A (fun t => V.mem t X)) : V.mem X A := by
  obtain ⟨U,u,e⟩ := h
  have d : U = X := by
    apply V.laws.ext
    intro t
    exact ⟨fun v => (e t ((V.laws.power_spec _ _).mp (a.sub _ u) t v)).mp v,
      fun v => (e t (s t v)).mpr v⟩
  exact d ▸ u

end Discrete
end Interval
end IU1636.Relative
