import IU11121RowsGraftedOrder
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

def Quota (V : ZFCModel.{0}) (κ : Measured.Kind) (N p T s a d l b f : V.obj) :=
  Truncation V κ N p T f b l ∧ ∃ x y, NatMul V.toSets a b x ∧
    NatMul V.toSets d (V.app f s) y ∧ V.sub x y

theorem dQuota (std : StandardApp V) (κ : Measured.Kind) (N p T s a d l b f : Nat) :
    V.D (fun z => Quota V κ (z N) (z p) (z T) (z s) (z a) (z d) (z l) (z b) (z f)) := by
  unfold Quota Truncation
  solvePositive11121 std

theorem quota_read (ms : V.mem s T) :
    Quota V κ N p T s α.val β.val l b f ↔ Truncation V κ N p T f b l ∧
      α * number V b ≤ β * number V (V.app f s) := by
  constructor
  · rintro ⟨tr,x,y,mx,my,le⟩
    rw [← num_recover tr.2.1,mul_iff] at mx
    rw [← num_recover (tr.1.2 _ ms).1,mul_iff] at my
    subst x y
    exact ⟨tr,le⟩
  rintro ⟨tr,le⟩
  refine ⟨tr,_,_,?_,?_,le⟩
  · nth_rw 1 [← num_recover tr.2.1]
    exact mul_iff.mpr rfl
  nth_rw 1 [← num_recover (tr.1.2 _ ms).1]
  exact mul_iff.mpr rfl

theorem multiply_trunc (std : StandardApp V) (sc : Scale V.toSets Φ N)
    (tree : InternalTree.Tree V.toSets κ Φ N p T r)
    (tr : Truncation V κ N p T f b l) (dp : 0 < δ) :
    ∃ u, Truncation V κ N p T u (number V b * δ).val l ∧
      ∀ v, V.mem v T → V.app u v = (number V (V.app f v)*δ).val := by
  obtain ⟨u,mu,bnd,ev⟩ := capped_multiply tr.1 (number V b * δ) δ
  have eq (v) (mv : V.mem v T) := ev v mv
    (mul_le_mul_of_nonneg_right (trunc_bound tr mv) dp.le)
  refine ⟨u,⟨mu,(number V b * δ).num,ProductSpace.N.pos.mp (times_pos (trunc_pos tr) dp),bnd,?_⟩,eq⟩
  intro s k n g P ms c mk
  exact scale_local std sc ms (cell_data tree ms c).1 tr.1 (tr.2.2.2.2 _ _ _ _ _ ms c mk)
    δ bnd (eq _ ms) (fun _ ch => eq _ ch.1)

theorem multiply_quota (std : StandardApp V) (sc : Scale V.toSets Φ N)
    (tree : InternalTree.Tree V.toSets κ Φ N p T r)
    (h : Quota V κ N p T r α.val β.val l γ.val f) (dp : 0 < δ) :
    ∃ u, Quota V κ N p T r α.val β.val l (γ*δ).val u := by
  obtain ⟨tr,le⟩ := (quota_read tree.2.1).mp h
  obtain ⟨u,tu,ev⟩ := multiply_trunc std sc tree tr dp
  rw [number_val] at tu le
  refine ⟨u,(quota_read tree.2.1).mpr ⟨tu,?_⟩⟩
  rw [ev _ tree.2.1,number_val,number_val,← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right le dp.le

end
end IU11121.Spectra.FreshRows
