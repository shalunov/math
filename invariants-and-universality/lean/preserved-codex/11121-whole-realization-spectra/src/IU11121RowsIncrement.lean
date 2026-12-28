import IU11121RowsStageGeneric
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F G H I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : IU11121.ProductSpace.N V}

open IU11121.Spectra.Recursive
variable {A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
  {A₂ B₂ C₂ x₂ y₂ v₂ G₂ : W'.obj}


open IU11121.InternalTree
local notation "Iℕ" => IU11121.ProductSpace.N

theorem geometric_step (w n x y : Iℕ V) (ih : w*y ≤ w*x+n*y) :
    w*(y*(w+1)) ≤ w*(x*w)+(n+1)*(y*(w+1)) := by
  have h : w*y ≤ y*(w+1) := by
    rw [mul_comm w,mul_add,mul_one]
    exact le_add_of_nonneg_right (ProductSpace.N.nonneg _)
  calc
    w*(y*(w+1)) = (w*y)*w + w*y := by rw [← mul_assoc,mul_add,mul_one]
    _ ≤ (w*x+n*y)*w + y*(w+1) := add_le_add
      (mul_le_mul_of_nonneg_right ih (ProductSpace.N.nonneg _)) h
    _ ≤ (w*x+n*y)*w + y*(w+1) + n*y := le_add_of_nonneg_right (ProductSpace.N.nonneg _)
    _ = w*(x*w)+(n+1)*(y*(w+1)) := by ring

def GeomStep (V : ZFCModel.{0}) (w v n : V.obj) :=
  ∃ x y a b c d, powerNat V.toSets w n x ∧ powerNat V.toSets v n y ∧
    NatMul V.toSets w x a ∧ NatMul V.toSets w y b ∧ NatMul V.toSets n y c ∧
    NatAdd V.toSets a c d ∧ V.sub b d

theorem geomStep_read : GeomStep V α.val β.val γ.val ↔
    α * internalExp β γ ≤ α * internalExp α γ + γ * internalExp β γ := by
  constructor
  · rintro ⟨x,y,a,b,c,d,hx,hy,ha,hb,hc,hd,h⟩
    rw [power_read] at hx hy
    subst x y
    rw [mul_iff] at ha hb hc
    subst a b c
    rw [add_iff] at hd
    subst d
    exact h
  exact fun h => ⟨_,_,_,_,_,_,power_read.mpr rfl,power_read.mpr rfl,mul_iff.mpr rfl,
    mul_iff.mpr rfl,mul_iff.mpr rfl,plus_spec _ _,h⟩

theorem geometric_sum (w n : Iℕ V) : w * internalExp (w+1) n ≤
    w * internalExp w n + n * internalExp (w+1) n := by
  have ind := V.induct (push w.val (V.env (w+1).val))
    (fun z => GeomStep V (z 1) (z 2) (z 0)) (by
      unfold GeomStep
      repeat' first | apply codepowerNat | apply codeNatMul | apply codeNatAdd |
        apply D.some | apply D.both | apply D.sub)
  apply geomStep_read.mp
  refine ind ?_ ?_ _ n.num
  · apply (geomStep_read (α:=w) (β:=w+1) (γ:=0)).mpr
    rw [exp_zero,exp_zero,zero_mul,add_zero]
  intro m mm ih
  let k : Iℕ V := ⟨m,mm⟩
  have h := (geomStep_read (α:=w) (β:=w+1) (γ:=k)).mp ih
  change GeomStep V w.val (w+1).val (V.succ k.val)
  rw [← next_val,geomStep_read,exp_next,exp_next]
  exact geometric_step w k _ _ h

theorem increment_lower (h : α * internalExp α δ < internalExp (α+1) δ) : α ≤ δ := by
  by_contra! lt
  have k := mul_le_mul_of_nonneg_right (step_le.mpr lt)
    (ProductSpace.N.nonneg (internalExp (α+1) δ))
  rw [add_mul,one_mul,add_comm] at k
  exact (lt_irrefl _ ((geometric_sum α δ).trans_lt
    ((add_lt_add_left h (δ * internalExp (α+1) δ)).trans_le k)))

end
end IU11121.Spectra.FreshRows
