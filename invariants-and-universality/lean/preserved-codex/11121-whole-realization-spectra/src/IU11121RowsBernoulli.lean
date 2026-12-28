import IU11121RowsPowers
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

theorem exp_pos (h : 0 < α) (n : Iℕ V) : 0 < internalExp α n := by
  obtain ⟨X,hX⟩ := V.map_space n.val α.val
  rw [← exp_count (α:=n) (β:=α) hX]
  obtain ⟨f,mf,_⟩ := fixed_map (ProductSpace.N.lt.mp h) n.val
  exact (number_pos (function_finite α.finite n.num hX)).mpr ⟨_,(hX _).mpr mf⟩

theorem bernoulli_step (a n x y : Iℕ V) (ih : (a+n)*x ≤ a*y) :
    (a+(n+1))*(x*a) ≤ a*(y*(a+1)) := by
  have h : (a+(n+1))*a ≤ (a+n)*(a+1) := by
    rw [← add_assoc,add_mul,one_mul,mul_add,mul_one]
    exact add_le_add le_rfl (le_add_of_nonneg_right (ProductSpace.N.nonneg n))
  rw [mul_comm x,mul_comm y,← mul_assoc]
  refine (mul_le_mul_of_nonneg_right h (ProductSpace.N.nonneg _)).trans ?_
  rw [mul_right_comm (a+n),← mul_assoc a (a+1) y,mul_right_comm a]
  exact mul_le_mul_of_nonneg_right ih (ProductSpace.N.nonneg _)

def BernoulliCode (V : ZFCModel.{0}) (a b n : V.obj) :=
  ∃ x y u v w, powerNat V.toSets a n x ∧ powerNat V.toSets b n y ∧
    NatAdd V.toSets a n u ∧ NatMul V.toSets u x v ∧ NatMul V.toSets a y w ∧ V.sub v w

theorem bernoulli_read : BernoulliCode V α.val (α+1).val β.val ↔
    (α+β) * internalExp α β ≤ α * internalExp (α+1) β := by
  constructor
  · rintro ⟨x,y,u,v,w,hx,hy,hu,hv,hw,h⟩
    rw [power_read] at hx hy
    rw [add_iff] at hu
    subst x y u
    rw [mul_iff] at hv hw
    subst v w
    exact h
  intro h
  exact ⟨_,_,_,_,_,power_read.mpr rfl,power_read.mpr rfl,plus_spec _ _,
    mul_iff.mpr rfl,mul_iff.mpr rfl,h⟩

theorem exp_bernoulli (a n : Iℕ V) :
    (a+n)*internalExp a n ≤ a*internalExp (a+1) n := by
  have all := V.induct (push a.val (V.env (a+1).val))
    (fun z => BernoulliCode V (z 1) (z 2) (z 0)) (by
      unfold BernoulliCode
      repeat' first | apply codepowerNat | apply codeNatAdd | apply codeNatMul |
        apply D.both | apply D.some | apply D.sub)
  apply bernoulli_read.mp
  refine all ?_ ?_ _ n.num
  · apply (bernoulli_read (α:=a) (β:=0)).mpr
    rw [exp_zero,exp_zero,add_zero]
  intro m hm ih
  let r : Iℕ V := ⟨m,hm⟩
  have h := (bernoulli_read (α:=a) (β:=r)).mp ih
  change BernoulliCode V a.val (a+1).val (V.succ r.val)
  rw [← next_val,bernoulli_read,exp_next,exp_next]
  exact bernoulli_step _ _ _ _ h

theorem exp_growth (h : 0 < α) :
    α * internalExp α (α*α) < internalExp (α+1) (α*α) := by
  have k := exp_bernoulli α (α*α)
  apply lt_of_mul_lt_mul_left _ (ProductSpace.N.nonneg α)
  rw [← mul_assoc]
  apply lt_of_lt_of_le _ k
  exact times_lt (by rw [add_comm];exact plus_incr _ h) (exp_pos h _)

end
end IU11121.Spectra.FreshRows
