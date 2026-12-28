import IU11121RowsCommonBase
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

theorem prepare_child (std : StandardApp V) (sc : Scale V.toSets Φ N)
    (tree : InternalTree.Tree V.toSets κ Φ N p T r)
    (h : Quota V κ N p T r α.val β.val l γ.val f) (bp : 0 < β) (dp : 0 < δ) :
    ∃ u, Truncation V κ N p T u (γ*(β*δ)).val l ∧ α*(γ*δ) ≤ number V (V.app u r) := by
  obtain ⟨tr,le⟩ := (quota_read tree.2.1).mp h
  obtain ⟨u,tu,ev⟩ := multiply_trunc std sc tree tr (times_pos bp dp)
  rw [number_val] at tu le
  refine ⟨u,tu,?_⟩
  rw [ev _ tree.2.1,number_val,← mul_assoc,← mul_assoc,mul_comm _ β]
  exact mul_le_mul_of_nonneg_right le dp.le

def ChildFloor (V : ZFCModel.{0}) (κ : Measured.Kind) (N π τ f v l b m u : V.obj) :=
  ∃ p T a x y, p = V.app π v ∧ T = V.app τ v ∧ a = V.app f v ∧ y = V.app u v ∧
    NatMul V.toSets a m x ∧ V.sub x y ∧ Truncation V κ N p T u b l

theorem dChildFloor (std : StandardApp V) (κ : Measured.Kind) (N π τ f v l b m u : Nat) :
    V.D (fun z => ChildFloor V κ (z N) (z π) (z τ) (z f) (z v) (z l) (z b) (z m) (z u)) := by
  unfold ChildFloor Truncation
  solvePositive11121 std

theorem common_weights (std : StandardApp V) (sc : Scale V.toSets Φ N)
    (br : BranchTrees V κ Φ N A π τ) (fa : FiniteSet V A) (fu : ForkUnion V s A τ U)
    (num : ∀ v, V.mem v A → V.mem (V.app f v) V.omega)
    (att : ∀ v, V.mem v A → Attains V κ N (V.app π v) (V.app τ v) v (V.app f v) β.val l)
    (bp : 0 < β) (dp : 0 < δ) :
    ∃ (c : Iℕ V) (σ : V.obj), 0 < c ∧ ∀ v, V.mem v A →
      Truncation V κ N (V.app π v) (V.app τ v) (V.app σ v) (c*(β*δ)).val l ∧
      number V (V.app f v)*(c*δ) ≤ number V (V.app (V.app σ v) v) := by
  obtain ⟨c,cp,qc⟩ := quota_common_base std sc br fa num att
  obtain ⟨Y,pr⟩ := V.cartesian U V.omega
  obtain ⟨R,rr⟩ := V.relate A (V.power Y)
    (push N (push π (push τ (push f (push l (push (c*(β*δ)).val (V.env (c*δ).val)))))))
    (fun z => ChildFloor V κ (z 2) (z 3) (z 4) (z 5) (z 0) (z 6) (z 7) (z 8) (z 1))
    (dChildFloor std κ 5 6 7 8 0 9 10 11 1)
  obtain ⟨σ,_,ev⟩ := select rr (by
    intro v mv
    obtain ⟨w,qw⟩ := family_read.mp qc _ mv
    have nv := num _ mv
    rw [← num_recover nv] at qw
    obtain ⟨u,tu,le⟩ := prepare_child std sc (br _ mv) qw bp dp
    have root := (br _ mv).2.1
    rw [ProductSpace.N.sub,num_recover (tu.1.2 _ root).1] at le
    refine ⟨u,(V.laws.power_spec _ _).mpr ?_,_,_,_,_,_,rfl,rfl,rfl,rfl,?_,le,tu⟩
    · intro z mz
      obtain ⟨x,mx,e⟩ := tu.1.1 _ mz
      exact (pr _).mpr ⟨x,_,(fu _).mpr (.inr ⟨v,mv,mx⟩),(tu.1.2 _ mx).1,e⟩
    change NatMul V.toSets (V.app f v) (c*δ).val (number V (V.app f v) * (c*δ)).val
    nth_rw 1 [← num_recover nv]
    exact mul_iff.mpr rfl)
  refine ⟨c,σ,cp,?_⟩
  intro v mv
  obtain ⟨_,_,_,x,_,rfl,rfl,rfl,rfl,mul,le,tr⟩ := ev _ mv
  change NatMul V.toSets (V.app f v) (c*δ).val x at mul
  rw [← num_recover (num _ mv),mul_iff] at mul
  subst x
  have root := (br _ mv).2.1
  refine ⟨tr,?_⟩
  have hn : V.mem (V.app (V.app σ v) v) V.omega := (tr.1.2 _ root).1
  rw [ProductSpace.N.sub,num_recover hn]
  exact le

end
end IU11121.Spectra.FreshRows
