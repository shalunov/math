import CHMany

/-! Independent high parts at consecutive stripes and the low part
obtained from the ordered pair of inherited tuple slots. -/
noncomputable section
open Equiv Function Filter Topology
namespace ToralAbC.Nested.Channel
open Symbolic Branch History Variable Scheduled Graded
open Feldman Spacer

theorem first_flat {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq Y] [DecidableEq Z] (f : X → Y × Z) (hf : Flat f) :
    Flat (fun x => (f x).1) := by
  intro y
  let E : {x // (f x).1 = y} ≃ Σ z, {x // f x = (y,z)} :=
    ⟨fun x => ⟨(f x.val).2,x.val,Prod.ext x.property rfl⟩,
      fun x => ⟨x.2.val,congrArg Prod.fst x.2.property⟩,fun _ => rfl,by
        rintro ⟨z,x,hx⟩
        have he := congrArg Prod.snd hx
        change (f x).2 = z at he
        subst z
        rfl⟩
  rw [Fintype.card_congr E,Fintype.card_sigma,Finset.sum_mul]
  by_cases hz : 0 < Fintype.card Z
  · apply Nat.eq_of_mul_eq_mul_right hz
    rw [Finset.sum_mul]
    simp only [mul_assoc,← Fintype.card_prod (α:=Y) (β:=Z),fun z => hf (y,z),
      Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_comm (Fintype.card Z)]
  · have h₀ : IsEmpty Z := Fintype.card_eq_zero_iff.mp (by omega)
    have hX : IsEmpty X := ⟨fun x => h₀.false (f x).2⟩
    simp

namespace Bank
variable {n : ℕ} {a : Angle} {s : Pos} (B : Bank n a s)

abbrev Bottom := B.Ix → Low n
abbrev TopDigits := B.Ix → Fin (radix n)
def chart : Fin s.val ≃ B.Bottom × B.TopDigits :=
  (B.F.oldCode.trans (piCongrRight (fun _ => split (prior n)))).trans
    (arrowProdEquivProdArrow _ _ _)

def upper (j : B.Out) (c : B.Cell) (z : B.Time) : B.TopDigits := fun i => B.axis j c i z

theorem chart_atom (j : B.Out) (c : B.Cell) (z : B.Time) :
    B.chart (B.atom j c z) = (B.offset j c,B.upper j c z) := by
  apply Prod.ext <;> funext i
  · exact congrArg Prod.fst (B.field j c z i)
  · exact congrArg Prod.snd (B.field j c z i)

theorem pair_high (j : B.Out) (c d : B.Cell) (hn : c ≠ d) (hv : B.block c = B.block d) :
    Flat (fun z => (B.upper j c z,B.upper j d z)) := by
  have hin (w : B.Cell) : Injective (B.idAt j w) := fun _ _ h => (B.id_fields h).1
  have hd (i l : B.Ix) : B.idAt j c i ≠ B.idAt j d l := by
    intro he
    obtain ⟨rfl,_,hh⟩ := B.id_fields he
    unfold select at hh
    rw [hv] at hh
    exact hn ((toggle _).injective hh)
  exact both_scales (s:=radix n) _ _ (hin c) (hin d) hd
    (fun i => B.flipAt i (B.select j c i)) (fun i => B.flipAt i (B.select j d i))

def cell (d : Fin (Twist.blocks n a.q)) (g : Fin B.F.groups.val) (v : B.F.Block)
    (xy : Fin s.val × Fin s.val) : B.Cell := B.address (d,g,v,xy)

theorem cell_block (d : Fin (Twist.blocks n a.q)) (g : Fin B.F.groups.val) (v : B.F.Block)
    (xy : Fin s.val × Fin s.val) : B.block (B.cell d g v xy) = v := by
  rw [block,cell,symm_apply_apply]

theorem pair_low (j : B.Out) (d : Fin (Twist.blocks n a.q))
    (g : Fin B.F.groups.val) (v : B.F.Block) :
    Flat fun xy => (B.offset j (B.cell d g v xy),B.offset j (B.cell (finRotate _ d) g v xy)) := by
  let δ : B.Bottom := fun i => lo (j (B.F.grid.visible v i))
  let E := (prodCongr B.chart B.chart).trans (prodProdProdComm _ _ _ _)
  have hf := ((first_flat _ ((B.F.joint_base d v).rename E)).rename
    (Equiv.addRight (δ,δ)))
  have h (b : Fin (Twist.blocks n a.q)) (xy : Fin s.val × Fin s.val) :
      B.offset j (B.cell b g v xy) = (B.chart (B.F.base b v xy.1 xy.2)).1 + δ := by
    funext i
    rw [offset,select,B.cell_block,tupleAt,cell,symm_apply_apply]
    rfl
  simp only [h]
  exact hf

end Bank

end ToralAbC.Nested.Channel
