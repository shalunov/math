import IU11121RowsCoveredWeights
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

theorem branch_credit (std : StandardApp V) (sc : Scale V.toSets Φ N)
    {f₀ f₁ : V.obj} {k n a : Iℕ V}
    (nd : Node V.toSets κ N s k.val) (cr : Creature V.toSets κ Φ N k.val (n+1).val g P)
    (pos : ∀ w, V.mem w P ↔ ∃ v, Child V.toSets κ N T s k.val v ∧ V.app v k.val = w)
    (ms : V.mem s T) (old : LocalBound V.toSets κ N T f s k.val g)
    (mf : V.Map f T V.omega) (m₀ : V.Map f₀ T V.omega) (m₁ : V.Map f₁ T V.omega)
    (bd : ∀ v, V.mem v T → V.sub (V.app f v) α.val)
    (b₀ : ∀ v, V.mem v T → V.sub (V.app f₀ v) β.val)
    (b₁ : ∀ v, V.mem v T → V.sub (V.app f₁ v) β.val)
    (sp : Space V (arity V.toSets κ N k.val) F) (bp : 0 < β)
    (cover : ∀ v, Child V.toSets κ N T s k.val v →
      number V (V.app f v) * a ≤ number V (V.app f₀ v) + number V (V.app f₁ v) + δ) :
    ∃ Y Z, WordTickets V κ N T f₀ s k.val Y ∧ WordTickets V κ N T f₁ s k.val Z ∧
      ∃ c u : Iℕ V, LocalCredit V κ Φ N g P Y k (residualNorm k n κ) c ∧
        LocalCredit V κ Φ N g P Z k (residualNorm k n κ) u ∧
        c ≤ maskFactor k * (number V F * β) ∧ u ≤ maskFactor k * (number V F * β) ∧
        number V (V.app f s) * (maskFactor k * (number V F * a)) ≤
          c + u + nextError k (number V F) β δ := by
  obtain ⟨v,mv,bv,ev⟩ := capped_multiply mf (α*a) a
  have val (t) (mt : V.mem t T) : V.app v t = (number V (V.app f t)*a).val := by
    apply ev t mt
    apply mul_le_mul_of_nonneg_right _ (ProductSpace.N.nonneg _)
    exact (at_most_num (finite_num V (mf.2 _ mt).1) α).mp (sub_bound (bd _ mt))
  have vl := scale_local std sc ms nd mf old a bv (val s ms) (fun _ h => val _ h.1)
  obtain ⟨X,Y,Z,wx,wy,wz,tx,ty,tz,inc⟩ := error_cover std sc nd cr pos mv m₀ m₁ bv b₀ b₁ sp
    (δ:=δ) (fun t h => by rw [val _ h.1,number_val];exact cover _ h)
  have pf : V.sub P F := fun _ l => (sp _).mpr (cr.2.2.2.2.1 _ l).1
  have fx := ticket_fin (fin_sub (finite_space (finite_num V (arity_number sc κ nd.1)) sp) pf)
    (α*a).finite tx
  have low := (local_equivalence std sc nd wx fx (finite_num V (mv.2 _ ms).1) bv sp).mp vl _ (mask_self sc cr)
  rw [val _ ms,number_val] at low
  have posB : 0 < number V β.val := by rw [number_val];exact bp
  obtain ⟨c,lc,left⟩ := absolute_credit sc cr sp β.finite posB ty
  obtain ⟨u,lu,right⟩ := absolute_credit sc cr sp β.finite posB tz
  have cc := credit_ceil (n:=n+1) sc cr sp β.finite ty lc
  have cu := credit_ceil (n:=n+1) sc cr sp β.finite tz lu
  rw [number_val] at cc cu left right
  refine ⟨Y,Z,wy,wz,c,u,lc,lu,cc,cu,?_⟩
  exact (show number V (V.app f s) * (maskFactor k * (number V F * a)) =
    maskFactor k * (number V F * (number V (V.app f s) * a)) by ring).le.trans
      (credit_step (low.trans inc) left right)

end
end IU11121.Spectra.FreshRows
