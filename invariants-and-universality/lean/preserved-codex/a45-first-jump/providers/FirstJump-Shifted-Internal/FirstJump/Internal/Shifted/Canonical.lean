import RR.ModelCubeAgreement
import FirstJump.Internal.Shifted.Tail
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace FirstJump.Internal.Shifted
open Classical RR.Internal
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 2300000
set_option maxRecDepth 4800
variable {Γ : Type u} {A : Ctx M Γ} {x y z : Γ → Real M} {i j k : Γ → N M}

open RR.Internal.Chart RR.Internal.Consumer Computes
variable {B b X Y r s t a c m : Real M} {n v k₀ : N M}


open Cubical Rounding
variable {f : Fn M}

def cutAt (B : Real M) (i n : N M) :=
  minim (fun a => ¬BoundAt B (coordinate i) 1 (S a) n)

def bracketTable (B : Real M) (j : N M) :=
  cp (cutAt B (lo j) (hi j)) (S (cutAt B (lo j) (hi j)))

theorem halfD (p : RV A x) (l : Num A i) (a : Num A j) (e : Num A k) :
    D A (fun z => ¬BoundAt (x z) (coordinate (i z)) 1 (S (k z)) (j z)) := by
  have h := (FnV.fixed (comparePC (M:=M) (coordinatePC ident.left) (kon 1)
    ident.right.left.succ ident.right.right).1).call (l.cp (e.cp a))
  simp only [lo_cp,hi_cp] at h
  exact ((bitD p h).eq (Num.const 1)).neg

theorem cutAtD (p : RV A x) (l : Num A i) (a : Num A j) :
    Num A (fun z => cutAt (x z) (i z) (j z)) :=
  minD (P:=fun z v => ¬BoundAt (x z) (coordinate (i z)) 1 (S v) (j z))
    (halfD p.up l.up a.up (Num.norm (V.last A)))

theorem bracketTableD (p : RV A x) : FnV A (fun z => bracketTable (x z)) :=
  let i := Num.norm (V.last A)
  let n := cutAtD p.up i.lo i.hi
  n.cp n.s

theorem cutAt_spec (v : Brackets f) (y : Cube f) (i n : N M) :
    (cutAt (Chart.record f) i n = 0 ∨
      BoundAt (Chart.record f) (coordinate i) 1 (cutAt (Chart.record f) i n) n) ∧
    ¬BoundAt (Chart.record f) (coordinate i) 1 (S (cutAt (Chart.record f) i n)) n := by
  let P := fun a => ¬BoundAt (Chart.record f) (coordinate i) 1 (S a) n
  have d : LocalPred M P := fun a => halfD (RV.const _) (Num.const _) (Num.const _) a
  have z : P (pow n) := fun r => nlt (within v y (.inr r)) (next _)
  have q := min_spec d ⟨_,z⟩
  refine ⟨?_,q.1⟩
  rcases casesN (cutAt (Chart.record f) i n) with h|⟨a,h⟩
  · exact .inl h
  refine .inr ?_
  rw [h]
  exact not_not.mp (q.2 a (by change a < cutAt (Chart.record f) i n;rw [h]; exact next _))

/-- Canonical dyadic brackets recovered from a strict chart. This operation
does not require the input chart to decide any equality case effectively. -/
theorem brackets_recovered (v : Brackets f) (y : Cube f) :
    Brackets (bracketTable (Chart.record f)) ∧ Cube (bracketTable (Chart.record f)) ∧
    Chart.record (bracketTable (Chart.record f)) = Chart.record f := by
  let B := Chart.record f
  have left (i : N M) : CrossLe (bracketTable B) i f i := by
    intro p n
    simp only [bracketTable,lo_cp,hi_cp]
    rcases (cutAt_spec v y i p).1 with z|u
    · rw [show cutAt B i p = 0 from z,zero_stretch]
      exact zle _
    obtain ⟨m,t⟩ := (Rounding.lt_iff v _ _ _).mp u
    apply cancel_stretch (n:=m)
    rw [stretch_swap (cutAt _ _ _),stretch_swap (hi _)]
    apply ll (stretch_mono _ (.inr t))
    rw [stretch_swap]
    exact stretch_mono _ (v.coherent i m n)
  have right (i : N M) : CrossLe f i (bracketTable B) i := by
    intro p n
    simp only [bracketTable,lo_cp,hi_cp]
    exact (total _ _).resolve_right fun t =>
      (cutAt_spec v y i n).2 ((Rounding.lt_iff v _ _ _).mpr ⟨p,t⟩)
  have d : Brackets (bracketTable B) := by
    refine ⟨graph_exists (bracketTableD (RV.const B) (A:=base M) |>.call (Num.norm (V.root M))),?_,
      fun i => via_middle (left i) (right i) v⟩
    intro i n
    simp only [bracketTable,lo_cp,hi_cp]
    exact .inl rfl
  refine ⟨d,?_,agree_record d v left right⟩
  intro i n
  simp only [bracketTable,lo_cp,hi_cp]
  exact within v y (cutAt_spec v y i n).1

end FirstJump.Internal.Shifted
