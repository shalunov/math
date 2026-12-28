import IU11121RowsThresholds
import IU11121RowsSupremum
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
variable {R : V.obj} {side : Bool}

open IU11121 (PosRat RatLT)
variable {z₀ z₁ l₀ r₀ l₁ r₁ l₂ r₂ : V.obj}

theorem stopping_gap (pa : PosRat V.toSets a) (pb : PosRat V.toSets b)
    (ab : RatLT V.toSets a b) :
    ∃ z, IU11121.Cut V.toSets z ∧ z ≠ V.empty ∧
      ∀ u v w, IU11121.Cut V.toSets u → IU11121.Cut V.toSets v → IU11121.Cut V.toSets w →
      IU11121.Add V.toSets u v w → ¬ V.mem a u → V.mem b w → V.sub z v := by
  obtain ⟨q,pq,l,k⟩ := rate_between pa pb ab
  obtain ⟨m,n,_,mn,rfl⟩ := read_pos pq
  obtain ⟨r,s,_,ms,rfl⟩ := read_pos pb
  obtain ⟨X,wx⟩ := low_set m n
  obtain ⟨Y,wy⟩ := low_set r s
  let x : Amount V := ⟨X,weight_cut mn wx⟩
  let y : Amount V := ⟨Y,weight_cut ms wy⟩
  have t : x < y := by
    apply lt_of_not_ge
    intro le
    have h : V.mem (frac m n) X := le _ ((wy _).mpr ⟨pq,k⟩)
    exact lt_irrefl _ ((frac_lt mn mn).mp ((wx _).mp h).2)
  obtain ⟨z,pz,small⟩ := amount_approx t
  refine ⟨z.val,z.cut,fun e => pz.ne' (amount_eq e),?_⟩
  intro u v w cu cv cw sum no hit
  let U : Amount V := ⟨u,cu⟩
  let W : Amount V := ⟨w,cw⟩
  let B : Amount V := ⟨v,cv⟩
  have sa : U ≤ x := le_of_not_gt fun h => no (h.le _ ((wx _).mpr ⟨pa,l⟩))
  have sb : y ≤ W := by
    intro i mi
    obtain ⟨pi,m⟩ := (wy _).mp mi
    exact cw.2.2 _ _ pi hit m
  have eq := (amount_read U B W).mp sum
  exact show z ≤ B from le_of_add_le_add_left
    (show U + z ≤ U + B from (add_le_add_left sa z).trans (small.trans (sb.trans_eq eq.symm)))

end
end IU11121.Spectra.FreshRows
