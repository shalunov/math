import RR.ModelCubeProgram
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

/-- A query is a model-finite list of strict affine signs on a rational atom. -/
def flag (w k : N M) := if Shows w (record (rational k)) then (1 : N M) else 0

theorem chartD {Y : Γ → Fn M} (v : FnV A Y) :
    RV A (fun z => record (Y z)) := by
  apply FnV.tape
  apply Num.cond
  · apply D.exN
    have a := (Num.norm (V.last A)).up
    have j := Num.norm (V.last A.up)
    have e := a.hi.hi.hi.hi.eq (Num.const 0)
    have w := v.up.up.call (a.lo.cp j)
    exact ((Num.cond e (Num.const _) (stretchD w.hi a.hi.hi.hi.lo)).add
      (stretchD a.hi.hi.lo j)).lt
        ((Num.cond e (stretchD w.lo a.hi.hi.hi.lo) (Num.const _)).add (stretchD a.hi.lo j))
  · exact Num.const _
  exact Num.const _

theorem flagD (a : Num A i) (b : Num A j) :
    Num A (fun z => flag (i z) (j z)) :=
  Num.cond (Consumer.showsD a (chartD (rationalD b))) (Num.const _) (Num.const _)

theorem flag_in (w : N M) : Inside (flag w) :=
  graph_exists (flagD (Num.const _) (Num.norm (V.root _)))

theorem flag_cap (w k : N M) : flag w k ≤ pow 0 := by
  rw [pow,stretch_zero]
  unfold flag;split
  · exact refl _
  exact zle _

/-- The payload is a section mask and the two grid exponents h,d. -/
def height (y : N M) := lo (hi y)
def width (y : N M) := hi (hi y)
def scale (y : N M) := plus (plus (width y) (height y)) (height y)
def payoff (y w : N M) :=
  score (clipped (lo y) (height y)) (height y) (pow (width y)) (flag w)

theorem scaleD (a : Num A i) : Num A (fun z => scale (i z)) :=
  (a.hi.hi.add a.hi.lo).add a.hi.lo

theorem term_def {u : Γ → N M} (a : Num A i) (b : Num A j) (c : Num A k) (d : Num A u) :
    Num A (fun z => term (clipped (i z) (j z) (k z)) (u z)) := by
  apply termD (U:=fun z => clipped (i z) (j z) (k z)) _ d
  have t := Num.norm (V.last A)
  exact (levelD b.up t).and (maskD a.up (c.up.cp t))

theorem payoffD (a : Num A i) (b : Num A j) : Num A (fun z => payoff (i z) (j z)) := by
  have h := a.hi.lo
  have n := stretchD (Num.const 1) a.hi.hi
  have t := (Num.norm (V.last A)).up
  have k := Num.norm (V.last A.up)
  have r := term_def a.lo.up.up h.up.up t k
  apply Num.add
  · apply accum_param n
    apply accum_param h.up
    exact timesD r (flagD b.up.up k)
  apply timesD _ (flagD b (Num.const _))
  apply Num.cut (stretchD (stretchD n h) h)
  apply accum_param n
  apply accum_param h.up
  exact r

theorem payoff_cap (y w : N M) : payoff y w ≤ pow (scale y) := by
  have e := score_cap (clippedD (lo y) (height y)) (fun _ _ b => b.1) (flag_in w)
    (flag_cap w) (pow (width y))
  rw [stretch_zero,dyadic_volume] at e
  exact e

end RR.Internal.Cubical
