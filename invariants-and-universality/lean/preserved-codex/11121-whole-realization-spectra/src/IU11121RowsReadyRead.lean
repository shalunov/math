import IU11121RowsUniformPrepared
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

variable {n₀ : Iℕ V}
variable {car : V.obj}

theorem ready_iff :
    ReadyAt V κ Φ N car p r n₀.val ↔ PreparedTree V κ Φ N car p r n₀ := by
  have a : smallNum V 4 = 4 := by simp only [smallNum]; ring
  have b : smallNum V 32 = 32 := by simp only [smallNum]; ring
  have c : smallNum V 6 = 6 := by simp only [smallNum]; ring
  unfold ReadyAt
  rw [← num_val V 4,← num_val V 32,← num_val V 6,a,b,c]
  constructor
  · rintro ⟨T,d,x,y,z,u,m,k,l,pw,dx,dy,nz,rfl,rfl,rfl,ml,tr,nn,ms,df⟩
    rw [binary_power] at pw
    subst d
    rw [mul_iff] at dx dy
    rw [add_iff] at nz
    subst x y z
    rw [← next_val] at ms
    rw [← next_val,← next_val] at df
    exact ⟨T,tr,nn,InternalTree.refl _ _,ms,l,ml,df⟩
  rintro ⟨T,tr,nn,_,ms,l,ml,df⟩
  refine ⟨T,_,_,_,_,_,_,_,l,binary_power.mpr rfl,mul_iff.mpr rfl,
    mul_iff.mpr rfl,add_iff.mpr rfl,rfl,rfl,rfl,ml,tr,nn,?_,?_⟩
  · rw [← next_val];exact ms
  rw [← next_val,← next_val]
  exact df

end
end IU11121.Spectra.FreshRows
