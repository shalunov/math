import IU11121RowsMoveCode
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


open IU16410.CohenRealization
variable {O : Forcing.Order V.toSets} {M₀ : Presentation O} {G₀ : Set V.obj}
variable {ι : V.obj → W.obj}

open IU11121.InternalTree
variable {D₀ : MeasuredIteration V Z J} {H₁ T₁ E₁ : W.obj}

variable {φ ψ : Formula} {σ : ℕ → V.obj}

local notation "Iℕ" => IU11121.ProductSpace.N
variable {κ : Measured.Kind} {Φ N car : V.obj} {book : ScaleBook D₀}

theorem choose_move (std : StandardApp V) (sc : Scale V.toSets Φ N)
    (all : ∀ x, V.mem x car ↔ InternalTree.Condition V.toSets κ Φ N x)
    (hp : InternalTree.Condition V.toSets κ Φ N p) (dense : DenseUnder V κ Φ N p D)
    (mj : V.mem j V.omega) (can : CanMove V κ Φ N car p j) :
    ∃ q, ReadingMove V κ Φ N car p q j D := by
  let a : Iℕ V := ⟨j,mj⟩
  rcases eq_or_lt_of_le (ProductSpace.N.nonneg a) with eq|pos
  · have h : j = (0:Iℕ V).val := congrArg Subtype.val eq.symm
    obtain ⟨q,U,r,qp,ready,tr,rd⟩ := first_read std sc all hp dense
    rw [h]
    exact ⟨q,⟨qp,r,ready_iff.mpr ready,fun i _ e => (V.succ_ne i e.symm).elim⟩,U,r,tr,rd⟩
  obtain ⟨n,hn⟩ := internal_gap (ge_one pos)
  rw [add_comm] at hn
  have val : j = (n+1).val := congrArg Subtype.val hn
  have sj := val.trans (next_val n)
  obtain ⟨r,hr⟩ := can _ n.num sj
  obtain ⟨q,U,gd,ready,tr,rd⟩ := next_read std sc all (ready_iff.mp hr) dense
  refine ⟨q,⟨gd.1,r,val.symm ▸ ready_iff.mpr ready,?_⟩,U,r,tr,rd⟩
  intro i mi eq
  have e := V.succ_inj mi n.num (eq.symm.trans sj)
  rw [e]
  exact ⟨hr,gd⟩

theorem TreeMove.valid (mv : TreeMove V κ Φ N car p q j) (mj : V.mem j V.omega) :
    InternalTree.Condition V.toSets κ Φ N q :=
  (ready_iff (n₀:=⟨j,mj⟩) |>.mp mv.2.choose_spec.1).condition

theorem TreeMove.aligned (mv : TreeMove V κ Φ N car p q j)
    (mi : V.mem i V.omega) (h : j = V.succ i) : Aligned V κ Φ N car p q i j := by
  obtain ⟨_,r,ready,old⟩ := mv
  exact ⟨r,(old _ mi h).1,ready,(old _ mi h).2⟩

end
end IU11121.Spectra.FreshRows
