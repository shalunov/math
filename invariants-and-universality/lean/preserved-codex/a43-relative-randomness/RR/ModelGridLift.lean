import RR.ModelGridSigns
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

def liftRows (F : N M → N M → Prop) (π : Fn M) (h a i : N M) :=
  inflate (F (π i)) h a

theorem liftD (p : SeqDef M F) (v : Inside π) (h a : N M) :
    SeqDef M (liftRows F π h a) := fun i z =>
  (levelD (Num.const _) z).and (p ((FnV.fixed v).call i) (prefD h z))

theorem lift_size (p : SeqDef M F) (u : ∀ i w, F i w → Level h w)
    (v : Uniform π n m t) (a : N M) :
    gridSize (liftRows F π h a) m = stretch (gridSize F n) (plus a t) := by
  have s : SeqDef M (liftRows F π h a) := liftD p v.1 _ _
  rw [rows_total s (n:=m) (d:=plus h a) (fun _ _ y => y.1),rows_total p u,stretch_assoc,
    ← accumulated (count_in p)]
  exact sum_pullback v (Radius.shift_inside (count_in p) a) (count_in s)
    (fun i _ => (inflate_card (p.row _) (finite_level (p.row _) (u _)) (u _) a).value)

theorem pad_sum (v : Inside f) (u : Inside g)
    (p : ∀ i, i < h → f i = stretch (g i) t)
    (s : ∀ i, h ≤ i → i < plus h a → f i = 0) :
    accum f (plus h a) = stretch (accum g h) t := by
  have e : accum f h = stretch (accum g h) t := by
    rw [← accumulated u]
    exact Listing.Lottery.sigma_eq v (Radius.shift_inside u t) p
  apply D.ind (r:=fun b => b ≤ a → accum f (plus h b) = stretch (accum g h) t) _ _ _ a (refl _)
  · let i := Num.norm (V.root M)
    exact (i.le (Num.const _)).imp ((accumD v ((Num.const h).add i)).eq (Num.const _))
  · intro _
    rwa [p0]
  intro i y b
  rw [ps,accum_s v,s _ (leP _ _) (strictR h (Sle.mp b)),p0]
  exact y (.inr (Sle.mp b))

theorem lift_energy (p : SeqDef M F) (u : ∀ i w, F i w → Level h w)
    (v : Uniform π n m t) (a : N M) :
    energy (liftRows F π h a) (plus h a) m = stretch (energy F h n) (plus (ev a) t) := by
  have s : SeqDef M (liftRows F π h a) := liftD p v.1 _ _
  rw [energy,energy,stretch_assoc,← accumulated (term_rows p _)]
  apply sum_pullback v (Radius.shift_inside (term_rows p h) _) (term_rows s _)
  intro i _
  exact pad_sum (term_in (s.row i)) (term_in (p.row _)) (fun _ r => term_old (p.row _) (u _) _ r)
    (fun _ r b => term_fresh (p.row _) r b)

end RR.Internal.Cubical
