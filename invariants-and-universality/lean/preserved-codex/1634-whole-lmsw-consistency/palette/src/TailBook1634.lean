import PaletteTwo1634
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
namespace IU1634.Native
open IU16410 (ZFCModel ordered_inj)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing
open IU16410.Construct (join join_iff join_bound)
noncomputable section
namespace Tail
open Palette
open Lock
variable {V : ZFCModel.{0}} {T B k K A d r i p q t : V.obj}

variable {X Y Z H C R S L F O W u j m x y z : V.obj}
open IU1634.Native.Canvas.System
open IU1634.Native.Face (totalize Within Ranks rankAt ranks)
variable {e f l h n a b c : V.obj}
variable {P : Poset V} {G : Set V.obj} {o : V.obj}
open IU1634.Syntax.LMSW (Square)

/-- A fixed ground decoder for countable decision tables over a raw record set. -/
structure Book (V : ZFCModel.{0}) (A : V.obj) where
  B : V.obj
  F : V.obj
  J : V.obj
  prod : V.Product V.omegaTwo V.omegaTwo B
  good : Universal V B V.omegaTwo F
  pick : ∀ W, (∀ t, V.mem t W → ∃ n p, V.mem n V.omega ∧ V.mem p A ∧ t = V.ordered n p) →
    V.AtMost W V.omega → ∃ i, V.mem i V.omegaTwo ∧ V.ev J i = W

theorem book (e : Base V T) (size : V.AtMost A V.omegaTwo) : Nonempty (Book V A) := by
  obtain ⟨B,b⟩ := V.cartesian V.omegaTwo V.omegaTwo
  obtain ⟨F,f⟩ := palette_two e b
  obtain ⟨X,x⟩ := V.cartesian V.omega A
  obtain ⟨S,s⟩ := V.defineSet (V.power X) (fun t => V.AtMost t V.omega)
    (DP.bound (DF.input _) (DF.const _ _))
  have v (t) : V.mem t S ↔ V.sub t X ∧ V.AtMost t V.omega := by rw [s,V.laws.power_spec]
  obtain ⟨I,J,m,j⟩ := inverse (countable_family (inf_two V) e.2.1.2.2.1
    (product_low x (inf_two V) (sub_bound (inf_sub (inf_two V))) size) (S:=S) (fun _ => (v _).mp))
  refine ⟨⟨B,F,J,b,f,?_⟩⟩
  intro W u l
  have h := (v W).mpr ⟨fun _ p => (x _).mpr (u _ p),l⟩
  exact ⟨_,ev_mem m h,j _ h⟩

namespace Book
variable {D : Book V A}

abbrev sheet (D : Book V A) (x y : V.obj) := V.ev D.J (val2 V D.F x y)

def Safe (P : Poset V) (W : V.obj) :=
  ∀ n p, V.atPair W n p → P.valid p

def Reads (D : Book V A) (P : Poset V) (g : Generic P G) (o : V.obj)
    (e : Coded V P) (z : (carrier e g o).ZFC) (Z D₀ : g.Domain) :=
  let E := model e g o z
  let X := E.power E.omega
  E.Map D₀ Z X ∧ ∃ L, E.Map L E.omegaTwo X ∧
    ∀ x y, V.mem x V.omegaTwo → V.mem y V.omegaTwo → Safe P (D.sheet x y) →
    ∀ n, V.mem n V.omega →
      (E.mem (inc g o n) (val2 E D₀ (E.ev L (inc g o x)) (E.ev L (inc g o y))) ↔
        ∃ p ∈ G, V.atPair (D.sheet x y) n p)
end Book
end Tail
end
end IU1634.Native
