import IU11121RowsCommonWeights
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

theorem carry_tickets (std : StandardApp V) (sc : Scale V.toSets Φ N)
    (nd : Node V.toSets κ N s k)
    (pos : ∀ w, V.mem w P ↔ ∃ v, Child V.toSets κ N T s k v ∧ V.app v k = w)
    (mf : V.Map f T V.omega) (bd : ∀ v, V.mem v T → V.sub (V.app f v) α.val)
    (wx : WordTickets V κ N T f s k X)
    (fit : ∀ w, V.mem w Q ↔ V.mem w P ∧ V.sub g w ∧ ∃ i, V.atPair X w i)
    (gh : V.sub g h) (fd : ForkDomain V κ N T s k Q A)
    (ch : ∀ v, Child V.toSets κ N U s k v ↔ V.mem v A)
    (mu : V.Map u U V.omega) (bu : ∀ v, V.mem v U → V.sub (V.app u v) b)
    (floor : ∀ v, V.mem v A → number V (V.app f v)*δ ≤ number V (V.app u v))
    (wy : WordTickets V κ N U u s k Y)
    (fx : FiniteSet V X) (fy : FiniteSet V Y) :
    weightBelow V X h * δ ≤ weightBelow V Y h := by
  obtain ⟨S,hs⟩ := child_tickets std κ bd N s k h
  obtain ⟨Z,hz⟩ := child_tickets std κ bu N s k h
  obtain ⟨C,rd⟩ := below_exists V X h
  obtain ⟨E,re⟩ := below_exists V Y h
  have left := ticket_equivalence std sc nd wx hs rd
  have right := ticket_equivalence std sc nd wy hz re
  have fc := fin_sub fx (show V.sub C X from fun _ l => ((rd _).mp l).1)
  have fe := fin_sub fy (show V.sub E Y from fun _ l => ((re _).mp l).1)
  have fs := finite_of_bound (show V.AtMost S C from ⟨left.choose,left.choose_spec.1,left.choose_spec.2.1⟩) fc
  have fz := finite_of_bound (show V.AtMost Z E from ⟨right.choose,right.choose_spec.1,right.choose_spec.2.1⟩) fe
  rw [weight_read rd,weight_read re,← (number_eq fs fc).mp left,← (number_eq fz fe).mp right,
    mul_right_comm]
  apply mul_le_mul_of_nonneg_right _ (ProductSpace.N.nonneg _)
  obtain ⟨B,pr⟩ := V.cartesian S δ.val
  rw [← number_val δ,← prod_count fs δ.finite pr]
  apply (number_le (finite_prod fs δ.finite pr) fz).mp
  obtain ⟨a,_,ba,ev⟩ := capped_multiply mf (α*δ) δ
  have eq (v) (mv : V.mem v T) : V.app a v = (number V (V.app f v)*δ).val :=
    ev v mv (mul_le_mul_of_nonneg_right
      ((at_most_num (finite_num V (mf.2 _ mv).1) α).mp (sub_bound (bd _ mv))) (ProductSpace.N.nonneg _))
  obtain ⟨L,hl⟩ := child_tickets std κ ba N s k h
  apply ZFCModel.trans (scale_children mf hs hl (fun _ cv => eq _ cv.1) pr)
  apply sub_bound
  intro z mz
  obtain ⟨v,i,cv,hv,mi,rfl⟩ := (hl _).mp mz
  rw [eq v cv.1] at mi
  have nonzero : 0 < number V (V.app f v) := by
    by_contra! no
    rw [le_antisymm no (ProductSpace.N.nonneg _),zero_mul] at mi
    exact V.laws.empty_spec i mi
  obtain ⟨j,mj⟩ := (number_pos (finite_num V (mf.2 _ cv.1).1)).mp nonzero
  have av := (fd v).mpr ⟨cv,(fit _).mpr ⟨(pos _).mpr ⟨v,cv,rfl⟩,join_sub (V:=V) gh hv,
    j,(wx _).mpr ⟨v,j,cv,mj,rfl⟩⟩⟩
  have cu := (ch v).mpr av
  have le := floor v av
  rw [ProductSpace.N.sub,num_recover (mu.2 _ cu.1).1] at le
  exact (hz _).mpr ⟨v,i,cu,hv,le i mi,rfl⟩

end
end IU11121.Spectra.FreshRows
