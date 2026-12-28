import IU11121RowsAbsoluteCredit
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
variable {κ : Measured.Kind} {N Φ P : V.obj}

def nextError (k f b e : Iℕ V) := maskFactor k * (f * e) + 4*(f*b)

theorem next_error_small (k f b e : Iℕ V)
    (h : internalExp 2 (k+1) * e ≤ b) :
    internalExp 2 k * nextError k f b e ≤ maskFactor k * (f*b) := by
  rw [exp_next] at h
  let d := maskFactor k
  let w := internalExp (V:=V) 2 k
  apply cancel_pos_left _ (two_positive V)
  calc
    _ = d*(f*(w*2*e))+(8*w)*(f*b) := by unfold nextError d w;ring
    _ ≤ d*(f*b)+d*(f*b) := add_le_add
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (ProductSpace.N.nonneg _))
        (ProductSpace.N.nonneg _))
      (mul_le_mul_of_nonneg_right (factor_room k) (ProductSpace.N.nonneg _))
    _ = _ := by unfold d;ring

theorem credit_step {x f k b e y z c u : Iℕ V}
    (bound : f*x ≤ y+z+f*e)
    (left : maskFactor k*y ≤ c + 2*(f*b)) (right : maskFactor k*z ≤ u + 2*(f*b)) :
    maskFactor k*(f*x) ≤ c+u+nextError k f b e := by
  refine (mul_le_mul_of_nonneg_left bound (ProductSpace.N.nonneg (maskFactor k))).trans ?_
  rw [mul_add,mul_add]
  exact (add_le_add_left (add_le_add left right) _).trans_eq (by unfold nextError;ring)

theorem add_weight (mf : V.Map f T V.omega) (e : Iℕ V) :
    ∃ a, V.Map a T V.omega ∧ ∀ s, V.mem s T →
      V.app a s = (number V (V.app f s)+e).val := by
  obtain ⟨r,rr⟩ := V.relate T V.omega (push f (V.env e.val))
    (fun z => ∃ x, V.atPair (z 2) (z 0) x ∧ NatAdd V.toSets x (z 3) (z 1))
    (by repeat' first | apply codeNatAdd | apply D.atPair | apply D.some | apply D.both)
  obtain ⟨a,ma,ev⟩ := select rr (by
    intro s ms
    exact ⟨_,(number V (V.app f s)+e).num,_,(mf.2 _ ms).2,by
      change NatAdd V.toSets (V.app f s) e.val (number V (V.app f s)+e).val
      nth_rw 1 [← num_recover (mf.2 _ ms).1]
      exact plus_spec _ _⟩)
  refine ⟨a,ma,?_⟩
  intro s ms
  obtain ⟨x,px,ad⟩ := ev _ ms
  change NatAdd V.toSets x e.val (V.app a s) at ad
  rw [← map_at mf (show V.atPair f s x from px),← num_recover (mf.2 _ ms).1,add_iff] at ad
  exact ad

end
end IU11121.Spectra.FreshRows
