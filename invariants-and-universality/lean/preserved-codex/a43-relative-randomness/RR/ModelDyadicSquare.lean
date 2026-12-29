import RR.ModelSignedCount
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal.Rounding
universe u
variable {M : Model.{u}}
open Classical Computes Listing Consumer Joint Radius
set_option maxHeartbeats 3000000
set_option maxRecDepth 4500

variable {Γ : Type u} {A : Ctx M Γ} {i j : Γ → N M}
variable {a b x y n k : N M} {f g h : Fn M}

/-- Internal unweighted sums, including nonstandard row lengths. -/
def addRow (f : Fn M) (i a : N M) := plus a (f i)
def accum (f : Fn M) (n : N M) := iter 0 (addRow f) n

theorem rowStep (h : Inside f) : Step (addRow f) :=
  fun a b => b.add ((FnV.fixed h).call a)

theorem accumD (h : Inside f) (v : Num A i) : Num A (fun z => accum f (i z)) :=
  Num.iter (s:=fun _ => addRow f) (Num.const _) v
    (rowStep h (Num.norm (V.last _)).up (Num.norm (V.last _)))

theorem accum_zero (h : Inside f) : accum f 0 = 0 := iter_zero _ (rowStep h)
theorem accum_s (h : Inside f) (n : N M) :
    accum f (S n) = plus (accum f n) (f n) := iter_succ _ (rowStep h) _

def times (x y : N M) := accum (fun _ => x) y
def square (x : N M) := times x x

theorem timesD (u : Num A i) (v : Num A j) :
    Num A (fun z => times (i z) (j z)) :=
  Num.iter (s:=fun z => addRow (fun _ => i z)) (Num.const _) v
    ((Num.norm (V.last _)).add u.up.up)

theorem const_in (a : N M) : Inside (fun _ => a) := graph_exists (Num.const _)
theorem times_zero (a : N M) : times a 0 = 0 := accum_zero (const_in _)
theorem times_s (a b : N M) : times a (S b) = plus (times a b) a := accum_s (const_in _) _

theorem times_add (a b c : N M) : times a (plus b c) = plus (times a b) (times a c) := by
  apply D.ind (r:=fun i => times a (plus b i) = plus (times a b) (times a i)) _ _ _ c
  · let t := Num.norm (V.root M)
    exact (timesD (Num.const _) ((Num.const b).add t)).eq
      ((Num.const _).add (timesD (Num.const a) t))
  · rw [p0,times_zero,p0]
  intro i h
  rw [ps,times_s,h,times_s,add_assoc]

theorem add_times (a b c : N M) : times (plus a b) c = plus (times a c) (times b c) := by
  apply D.ind (r:=fun i => times (plus a b) i = plus (times a i) (times b i)) _ _ _ c
  · let t := Num.norm (V.root M)
    exact (timesD (Num.const _) t).eq ((timesD (Num.const a) t).add (timesD (Num.const b) t))
  · rw [times_zero,times_zero,times_zero,p0]
  intro i h
  rw [times_s,h,times_s,times_s,add_swap]

theorem unit_times (b : N M) : times 1 b = b := by
  apply D.ind (r:=fun i => times 1 i = i) _ _ _ b
  · let t := Num.norm (V.root M)
    exact (timesD (Num.const _) t).eq t
  · exact times_zero _
  intro i h
  rw [times_s,h,show (1:N M) = S 0 from rfl,ps,p0]

theorem times_comm (a b : N M) : times a b = times b a := by
  apply D.ind (r:=fun i => times a i = times i a) _ _ _ b
  · let t := Num.norm (V.root M)
    exact (timesD (Num.const _) t).eq (timesD t (Num.const a))
  · have e := add_times 0 0 a
    rw [p0] at e
    exact (times_zero _).trans (cancel ((p0 _).trans e))
  intro i h
  rw [times_s,h]
  rw [show S i = plus i 1 by rw [show (1:N M) = S 0 from rfl,ps,p0],add_times,unit_times]

theorem times_scale (a b k : N M) : times (stretch a k) b = stretch (times a b) k := by
  apply D.ind (r:=fun i => times (stretch a i) b = stretch (times a b) i) _ _ _ k
  · let t := Num.norm (V.root M)
    exact (timesD (stretchD (Num.const _) t) (Num.const _)).eq (stretchD (Num.const _) t)
  · rw [stretch_zero,stretch_zero]
  intro i h
  rw [stretch_s,add_times,h,stretch_s]

theorem times_pow (a k : N M) : times (pow k) a = stretch a k := by
  rw [pow,times_scale,unit_times]

theorem square_scale (a k : N M) : square (stretch a k) = stretch (square a) (ev k) := by
  rw [square,times_scale,times_comm,times_scale,← stretch_assoc]
  rfl

theorem square_mono (l : a ≤ b) : square a ≤ square b := by
  obtain ⟨x,rfl⟩ := apart l
  rw [square,square,add_times,times_add]
  exact ll (leP _ _) (leP _ _)

theorem young_ordered (h : a ≤ b) :
    ev (times a b) ≤ plus (square a) (square b) := by
  obtain ⟨x,rfl⟩ := apart h
  rw [ev,square,square,add_times,times_add a a,← add_assoc (times a a) (plus _ _) _,
    comm (times a a) (plus _ _),add_assoc (plus _ _) (times a a)]
  apply monoR
  rw [times_add x,times_comm x a,← add_assoc]
  exact leP _ _

theorem young (a b : N M) : ev (times a b) ≤ plus (square a) (square b) := by
  rcases total a b with h|h
  · exact young_ordered h
  rw [times_comm,comm]
  exact young_ordered (.inr h)

/-- Dyadic Young inequality. It gives the integrated Cauchy estimate
without square roots or a square-root choice in the model. -/
theorem cross (x h k : N M) :
    stretch (stretch x (S k)) h ≤ plus (stretch (pow h) h) (stretch (square x) (ev k)) := by
  have y := young (pow h) (stretch x k)
  rw [times_pow,square_scale,square,times_pow] at y
  rwa [stretch_s,stretch_add]

end RR.Internal.Rounding
