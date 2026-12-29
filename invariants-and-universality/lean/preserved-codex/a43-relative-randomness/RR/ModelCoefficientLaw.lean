import RR.ModelBessel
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

def energy (C : N M → N M → Prop) (h n : N M) :=
  accum (fun i => accum (term (C i)) h) n

def volume (h n : N M) := stretch (stretch n h) h
def reserve (C : N M → N M → Prop) (h n : N M) := cut (volume h n) (energy C h n)

theorem accumulated (v : Inside f) (k n : N M) :
    accum (fun i => stretch (f i) k) n = stretch (accum f n) k := by
  have y := shift_inside v k
  apply D.ind (r:=fun t => accum (fun i => stretch (f i) k) t = stretch (accum f t) k) _ _ _ n
  · let t := Num.norm (V.root M)
    exact (accumD y t).eq (stretchD (accumD v t) (Num.const _))
  · rw [accum_zero y,accum_zero v,zero_stretch]
  intro i h
  rw [accum_s y,accum_s v,stretch_add,h]

theorem term_rows (v : SeqDef M C) (h : N M) : Inside (fun i => accum (term (C i)) h) := by
  let i := Num.norm (V.root M)
  apply graph_exists
  apply accum_param (Num.const _)
  exact termD (A:=(base M).up) (U:=fun z => C (asN M z.1))
    (v i.up.up (Num.norm (V.last _))) (Num.norm (V.last _))

theorem grid_cap (v : SeqDef M C) (s : ∀ i w, C i w → Level h w) (n : N M) :
    gridSize C n ≤ stretch n h := by
  rw [rows_total v s,← times_pow]
  exact sum_sub (count_in v) (const_in _) (fun i _ =>
    (finite_level (v.row i) (s i)).subset (level_count _) (s i))

theorem total_cap (v : SeqDef M C) (s : ∀ i w, C i w → Level h w) (n : N M) :
    energy C h n ≤ stretch (gridSize C n) h := by
  rw [rows_total v s,← accumulated (count_in v)]
  exact sum_sub (term_rows v h) (shift_inside (count_in v) h)
    (fun i _ => ll (leQ _ _) (bessel v s i))

/-- Each atom (i,k) is labelled by k and has integer weight equal to
the squared difference of the two counts in its section. The residue
is assigned to the zero point. -/
theorem normalized (v : SeqDef M C) (s : ∀ i w, C i w → Level h w) (n : N M) :
    plus (energy C h n) (reserve C h n) = volume h n := by
  have l : energy C h n ≤ volume h n :=
    ll (total_cap v s n) (stretch_mono h (grid_cap v s n))
  obtain ⟨u,e⟩ := apart l
  rw [reserve,e,Exit.cut_plus]

theorem dyadic_volume (h d : N M) : volume h (pow d) = pow (plus (plus d h) h) := by
  rw [volume,pow,← stretch_assoc,← stretch_assoc,← add_assoc]
  rfl

def weighted (C : N M → N M → Prop) (v : Fn M) (a k : N M) :=
  times (term (C a) k) (v k)

def score (C : N M → N M → Prop) (h n : N M) (v : Fn M) :=
  plus (accum (fun i => accum (weighted C v i) h) n) (times (reserve C h n) (v 0))

theorem weightedD (v : SeqDef M C) (q : Inside f) (a : Num A i) (b : Num A j) :
    Num A (fun z => weighted C f (i z) (j z)) :=
  timesD (termD (U:=fun z => C (i z)) (v a.up (Num.norm (V.last _))) b)
    ((FnV.fixed q).call b)

theorem weighted_rows (v : SeqDef M C) (q : Inside f) (h : N M) :
    Inside (fun i => accum (weighted C f i) h) := by
  apply graph_exists
  apply accum_param (Num.const h)
  exact weightedD v q (Num.norm (V.root M)).up (Num.norm (V.last _))

end RR.Internal.Energy
