import IU11121RowsLevelInduction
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
variable {π τ σ : V.obj}
variable {R : V.obj} {side : Bool}

theorem capture_bound {a b e x y t w d : Iℕ V}
    (bp : 0 < β) (dp : 0 < d)
    (slack : β * (d*γ + 3*δ) ≤ d*α*δ)
    (ratio : α*t ≤ β*w) (wt : w ≤ t) (ab : a*t*(d+1) = d*b)
    (sm : d*e ≤ b) (av : x*d ≤ b) (all : w*a ≤ x+y+e) :
    γ*b ≤ δ*y := by
  have atb : a*t ≤ b := by
    apply cancel_pos_right _ (next_pos d)
    rw [ab,mul_comm b]
    exact mul_le_mul_of_nonneg_right (plus_incr d ProductSpace.N.one_pos).le
      (ProductSpace.N.nonneg _)
  have wa : w*a ≤ b := (mul_le_mul_of_nonneg_right wt (ProductSpace.N.nonneg a)).trans
    ((mul_comm t a).le.trans atb)
  have cost : d*α*b ≤ β*(d*y+3*b) := by
    calc
      _ = α*(d*b) := by ring
      _ = (α*t)*(a*(d+1)) := by rw [← ab];ring
      _ ≤ (β*w)*(a*(d+1)) := mul_le_mul_of_nonneg_right ratio (ProductSpace.N.nonneg _)
      _ = β*(d*(w*a)+w*a) := by ring
      _ ≤ β*(d*(x+y+e)+b) := mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left all dp.le) wa) bp.le
      _ = β*(d*y+(x*d+d*e+b)) := by ring
      _ ≤ β*(d*y+(b+b+b)) := mul_le_mul_of_nonneg_left
        (add_le_add_right (add_le_add_left (add_le_add av sm) _) _) bp.le
      _ = _ := by ring
  apply cancel_pos_left _ (times_pos bp dp)
  apply le_of_add_le_add_right (a:=β*(3*δ)*b)
  calc
    _ = β*(d*γ+3*δ)*b := by ring
    _ ≤ d*α*δ*b := mul_le_mul_of_nonneg_right slack (ProductSpace.N.nonneg _)
    _ = d*α*b*δ := by ring
    _ ≤ β*(d*y+3*b)*δ := mul_le_mul_of_nonneg_right cost (ProductSpace.N.nonneg _)
    _ = _ := by ring

theorem avoid_ceiling
    {x b d : Iℕ V}
    (block : ∀ q, ¬AvoidingTree V κ Φ N p r B (1:Iℕ V).val d.val (1:Iℕ V).val l q)
    (avoid : BranchSuccess V κ Φ N p B R l m r x.val b.val false) :
    x * d ≤ b := by
  rcases avoid with zero|⟨q,U,⟨tq,qp,near,un⟩,att⟩
  · rw [show x = 0 from ProductSpace.N.ext zero,zero_mul]
    exact ProductSpace.N.nonneg _
  by_contra! h
  have bp : 0 < b := by
    have xp : 0 < x := by
      by_contra! no
      rw [le_antisymm no (ProductSpace.N.nonneg _),zero_mul] at h
      exact h.not_ge (ProductSpace.N.nonneg _)
    obtain ⟨_,_,tr,le⟩ := (attain_read tq.2.1 (α:=x) (β:=b)).mp att
    exact xp.trans_le (cancel_pos_right
      (le.trans (mul_le_mul_of_nonneg_left (trunc_bound tr tq.2.1) (ProductSpace.N.nonneg _))) (trunc_pos tr))
  exact block q ⟨U,tq,qp,near,attain_smaller tq.2.1 bp
    (α:=x) (γ:=1) (δ:=d) (by rw [one_mul];exact h.le) att,un⟩

end
end IU11121.Spectra.FreshRows
