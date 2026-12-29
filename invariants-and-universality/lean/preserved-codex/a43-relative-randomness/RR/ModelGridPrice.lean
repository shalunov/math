import RR.ModelGridLift
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal.Cubical
universe u
variable {M : Model.{u}}
open Classical Computes Listing Consumer Chart
set_option maxHeartbeats 4500000
set_option maxRecDepth 5500

variable {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M}
variable {m n x y z w a b c h d l r s t p q : N M} {P Q : N M → Prop}
variable {F G : N M → N M → Prop} {f g : Fn M}


open Rounding
variable {u₀ v₀ k₀ i₀ : N M}

open Energy
variable {o : Op M} {e : N M} {baseTape : Real M}

open Representation Joint
variable {B R T U X Y : Real M} {p₁ q₁ : Op M}

variable {π : Fn M}

theorem added_volume (d t h a : N M) :
    plus (plus (plus d t) (plus h a)) (plus h a) =
      plus (plus (plus d h) h) (plus (ev a) t) := by
  rw [add_swap d t h a,add_swap (plus d h) (plus t a) h a,add_assoc t a a,
    comm t (plus a a)]
  rfl

theorem added_grid (d t h a : N M) :
    plus (plus d t) (plus h a) = plus (plus d h) (plus a t) := by
  rw [add_swap d t h a,comm t a]

theorem lift_weight (p : SeqDef M F) (u : ∀ i w, F i w → Level h w)
    (v : Uniform π n m t) (q : Inside f) (a : N M) :
    accum (fun i => accum (weighted (liftRows F π h a) f i) (plus h a)) m =
      stretch (accum (fun i => accum (weighted F f i) h) n) (plus (ev a) t) := by
  have s : SeqDef M (liftRows F π h a) := liftD p v.1 _ _
  rw [stretch_assoc,← accumulated (weighted_rows p q _)]
  apply sum_pullback v (Radius.shift_inside (weighted_rows p q h) _) (weighted_rows s q _)
  intro i _
  apply pad_sum (graph_exists (weightedD s q (Num.const _) (Num.norm (V.root M))))
    (graph_exists (weightedD p q (Num.const _) (Num.norm (V.root M))))
  · intro j b
    rw [weighted,weighted,liftRows,term_old (p.row _) (u _) _ b,times_scale]
  intro j b c
  rw [weighted,liftRows,term_fresh (p.row _) b c,times_comm,times_zero]

theorem lift_score (p : SeqDef M F) (u : ∀ i w, F i w → Level h w)
    (v : Uniform π (pow d) (pow (plus d t)) t) (q : Inside f) (a : N M) :
    score (liftRows F π h a) (plus h a) (pow (plus d t)) f =
      stretch (score F h (pow d) f) (plus (ev a) t) := by
  have e : volume (plus h a) (pow (plus d t)) = stretch (volume h (pow d)) (plus (ev a) t) := by
    rw [dyadic_volume,dyadic_volume,added_volume,show pow (plus (plus (plus d h) h) (plus (ev a) t)) = stretch (pow (plus (plus d h) h)) (plus (ev a) t) from stretch_assoc 1 _ _]
  rw [score,score,lift_weight p u v q,Energy.reserve,Energy.reserve,e,lift_energy p u v,cut_scaled,
    times_scale,stretch_add]

theorem lift_price (p : SeqDef M F) (u : ∀ i w, F i w → Level h w)
    (v : Uniform π (pow d) (pow (plus d t)) t) (q : Inside f) (a : N M)
    (e : stretch (score F h (pow d) f) l < volume h (pow d)) :
    stretch (score (liftRows F π h a) (plus h a) (pow (plus d t)) f) l <
      volume (plus h a) (pow (plus d t)) := by
  rw [lift_score p u v q,stretch_swap,dyadic_volume,added_volume,show pow (plus (plus (plus d h) h) (plus (ev a) t)) = stretch (pow (plus (plus d h) h)) (plus (ev a) t) from stretch_assoc 1 _ _]
  rw [dyadic_volume] at e
  exact stretch_lt _ e

theorem lift_mass (p : SeqDef M F) (u : ∀ i w, F i w → Level h w)
    (v : Uniform π (pow d) (pow (plus d t)) t) (a : N M)
    (e : stretch k₀ (plus d h) ≤ stretch (gridSize F (pow d)) l) :
    stretch k₀ (plus (plus d t) (plus h a)) ≤
      stretch (gridSize (liftRows F π h a) (pow (plus d t))) l := by
  rw [lift_size p u v,added_grid,stretch_assoc k₀,stretch_swap (gridSize _ _)]
  exact stretch_mono _ e

end RR.Internal.Cubical
