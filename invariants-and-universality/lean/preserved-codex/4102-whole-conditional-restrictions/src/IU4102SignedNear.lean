import IU4101PhysicalTopology
import IU4102DiagramTests
import IU4102ObserverClopen
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form
universe u

/-- Uniform bounds for old tests below any *internal* natural number. -/
theorem rowsNearBound {V : Type u} [Membership V V] (H : ZF V) {w X O I z o N : V}
    (hw : omega w)
    (single : ∀ j, j ∈ w → ∃ k, k ∈ w ∧ ∀ x y, x ∈ X → y ∈ X →
      Near w I z o N k x y → (row O j x ↔ row O j y)) :
    ∀ n, n ∈ w → ∃ k, k ∈ w ∧ ∀ j x y, j ∈ n → x ∈ X → y ∈ X →
      Near w I z o N k x y → (row O j x ↔ row O j y) := by
  refine stepInduction H hw _
    (ex (both (.mem 0 2) (.all (.all (.all (.imp (.mem 2 4) (.imp (.mem 1 6)
      (.imp (.mem 0 6) (.imp (nearF 5 8 9 10 11 3 1 0)
        (iffF (rowF 7 2 1) (rowF 7 2 0)))))))))))
    (push w (push X (push O (push I (push z (push o fun _ => N))))))
    (by intro; simp only [exS,andS,sat,nearS,iffS,rowS,push]) ?_ ?_
  · exact fun n nw nz => ⟨n,nw,fun j _ _ jn => (nz j jn).elim⟩
  rintro n m nw _ nm ⟨k,kw,prev⟩
  obtain ⟨l,lw,last⟩ := single n nw
  obtain ⟨d,dw,kd,ld⟩ := jointLength H hw kw lw
  refine ⟨d,dw,?_⟩
  intro j x y jm hx hy close
  rcases (nm j).mp jm with jn | rfl
  · exact prev j x y jn hx hy (fun q i r s b c qk => close q i r s b c (kd _ qk))
  exact last x y hx hy (fun q i r s b c ql => close q i r s b c (ld _ ql))

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift Classical
open IU4101PhysicalTopology IU4101FiniteBasis IU4101SignedBasis IU4101DenseMixed
local instance instModelMem (M : Model.{u}) : Membership M.obj M.obj := membership M

/-- Signed finite cylinders on the unchanged raw space are decided by
a bounded stretch of physical cells, even at nonstandard word lengths. -/
theorem signedNear {M : Model.{u}} (P : RawPlan M) {C R I z o N : M.obj}
    (basis : Refined P C R)
    (single : ∀ j, M.mem j M.omega → ∃ k, M.mem k M.omega ∧
      ∀ x y, M.mem x P.X → M.mem y P.X → Near M.omega I z o N k x y →
        (row P.O j x ↔ row P.O j y)) :
    ∀ j, M.mem j M.omega → ∃ k, M.mem k M.omega ∧
      ∀ x y, M.mem x P.X → M.mem y P.X → Near M.omega I z o N k x y →
        (row R j x ↔ row R j y) := by
  intro j jw
  let w : IU823FO.N M := ⟨j,jw⟩
  let f : Fn M := fun i => lo (pred (look w i))
  let i := Num.norm (V.root M)
  obtain ⟨n,hn⟩ := prefix_bounded (f:=f)
    (graph_exists ((Num.const w).look i).pred.lo) (lo w)
  obtain ⟨k,kw,read⟩ := rowsNearBound P.H P.hw single n.v n.ok
  refine ⟨k,kw,?_⟩
  intro x y hx hy close
  change row R w.v x ↔ row R w.v y
  rw [basis.rows,basis.rows,and_iff_right hx,and_iff_right hy]
  unfold AllTests Test
  apply forall_congr'
  intro l
  refine imp_congr_right fun hl => imp_congr_right fun _ => ?_
  rw [basis.signed_rows,basis.signed_rows,and_iff_right hx,and_iff_right hy]
  have h := read (f l).v x y (hn l hl) hx hy close
  unfold signed
  split
  · exact h
  exact not_congr h

#print axioms rowsNearBound
#print axioms signedNear
end IU4102.Native
