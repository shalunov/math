import RR.ModelCoefficientLaw
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal.Energy
universe u
variable {M : Model.{u}}
open Classical Computes Listing Consumer Chart Radius Rounding
set_option maxHeartbeats 3000000
set_option maxRecDepth 4500

variable {Γ : Type u} {A : Ctx M Γ} {i j : Γ → N M}
variable {P Q : N M → Prop} {a b c d x y z w k n h t : N M} {f g : Fn M}
variable {C U : N M → N M → Prop} {m j₀ l r : N M}

theorem times_cap (b : x ≤ pow t) (y : N M) : times y x ≤ stretch y t := by
  rw [times_comm,← times_pow]
  exact times_mono b _

theorem score_cap (v : SeqDef M C) (s : ∀ i w, C i w → Level h w)
    (q : Inside f) (e : ∀ k, f k ≤ pow t) (n : N M) :
    score C h n f ≤ stretch (volume h n) t := by
  have u := term_rows v h
  rw [score,← normalized v s n,stretch_add]
  apply sum_mono _ (times_cap (e 0) _)
  rw [energy,← accumulated u]
  apply sum_sub (weighted_rows v q h) (shift_inside u t)
  intro i _
  have j := term_in (v.row i)
  rw [← accumulated j]
  exact sum_sub (graph_exists (weightedD v q (Num.const i) (Num.norm (V.root M))))
    (shift_inside j t) (fun k _ => times_cap (e k) _)

theorem ball_score (v : SeqDef M C) (b : Inside g) (q : Inside f)
    (e : ∀ k, k < h → Close g k j₀ → f k = pow t) (n : N M) :
    stretch (ballEnergy C g j₀ h n) t ≤ score C h n f := by
  have y : Inside (fun i => accum (contribution C g j₀ i) h) := by
    apply graph_exists
    apply accum_param (Num.const _)
    exact contributionD v b _ (Num.norm (V.root M)).up (Num.norm (V.last _))
  apply ll _ (leP _ _)
  rw [ballEnergy,← accumulated y]
  apply sum_sub (shift_inside y t) (weighted_rows v q h)
  intro i _
  have z : Inside (contribution C g j₀ i) :=
    graph_exists (contributionD v b _ (Num.const _) (Num.norm (V.root M)))
  rw [← accumulated z]
  apply sum_sub (shift_inside z t)
    (graph_exists (weightedD v q (Num.const i) (Num.norm (V.root M))))
  intro k l
  rw [contribution]
  split
  · rename_i c
    rw [weighted,e _ l c,times_comm,times_pow]
    exact refl _
  rw [zero_stretch]
  exact zle _

theorem sum_scale (q : Inside f) (x n : N M) :
    accum (fun i => times x (f i)) n = times x (accum f n) := by
  have y : Inside (fun i => times x (f i)) :=
    graph_exists (timesD (Num.const _) ((FnV.fixed q).call (Num.norm (V.root M))))
  apply D.ind (r:=fun t => accum (fun i => times x (f i)) t = times x (accum f t)) _ _ _ n
  · let t := Num.norm (V.root M)
    exact (accumD y t).eq (timesD (Num.const _) (accumD q t))
  · rw [accum_zero y,accum_zero q,times_zero]
  intro i h
  rw [accum_s y,accum_s q,times_add,h]

theorem sub_times (q : Inside f) (b : Inside g) (x : N M)
    (p : ∀ i, i < n → x ≤ f i) :
    times x (accum g n) ≤ accum (fun i => times (f i) (g i)) n := by
  let i := Num.norm (V.root M)
  rw [← sum_scale b]
  exact sum_sub (graph_exists (timesD (Num.const _) ((FnV.fixed b).call i)))
    (graph_exists (timesD ((FnV.fixed q).call i) ((FnV.fixed b).call i)))
    (fun i h => times_mono (p _ h) _)

end RR.Internal.Energy
