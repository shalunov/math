import MartinLR.Weighted.Integral
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift.Energy
noncomputable section
namespace MartinLR.Weighted
universe u
variable {M : Model.{u}}
open Classical Computes
set_option maxHeartbeats 3000000
set_option maxRecDepth 5500
variable {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M}
variable {o a b c d : Fn M} {B X Y : Real M}
variable {n m s t h p q v w x y z : N M}
open Shift
variable {F : N M → Real M → N M}

theorem scalar_integral (d : Scalar F) (t : N M) (u : Num A i) :
    Num A (fun z => integral t (F (i z))) := by
  let v := Num.norm (V.last A)
  exact sigmaD (F:=fun z => mask t (F (i z))) (Num.const _)
    (Num.cond (levelD (Num.const _) v) (d u.up (sampleD v)) (Num.const _))
theorem integral_sum (d : Scalar F) (t h : N M) :
    integral t (partialSum F h) = sigma h (fun i => integral t (F i)) := by
  have a : Inside (fun i => integral t (F i)) :=
    graph_exists (scalar_integral d _ (Num.norm (V.root M)))
  apply D.ind (r:=fun j => integral t (partialSum F j) =
    sigma j (fun i => integral t (F i))) _ _ _ h
  · let k := Num.norm (V.root M)
    exact (scalar_integral (sumD d) _ k).eq (sigmaD k (FnV.fixed a))
  · rw [sum0 d,integral_const,zero_stretch,sigma0 a]
  intro j p
  rw [sumS d,integral_plus (Scalar.row (sumD d) _) (d.row _),p,sigmaS a]

def weight (X : Real M) (t n : N M) (r : Real M) := universal (join X r) n t
def average (X : Real M) (n t : N M) := integral t (weight X t n)
def averaged (X : Real M) (n k : N M) :=
  stretch (average X n (lo (div2 k))) (hi (div2 k))

theorem weight_scalar (X : Real M) (t : N M) : Scalar (weight X t) :=
  fun n r => joinUniD X r n (Num.const _)
theorem averagePC (X : Real M) : Effective X (average X) := by
  apply sigmaPC (F:=fun i => mask (hi i) (weight X (hi i) (lo i))) (lastWordPC ident.right).succ
  exact (levelPC ident.left.right ident.right).choose
    (joinUniPC ident.right ident.left.left ident.left.right) (kon _)
theorem averagedPC (X : Real M) : Effective X (averaged X) := by
  let d := (compDiv (bit X)).ap ident.right
  exact stretchPC ((averagePC X).read ident.left d.left) d.right

theorem avg_even (X : Real M) (n s : N M) : averaged X n (ev s) = average X n s := by
  rw [averaged,div_even,lo_cp,hi_cp,stretch_zero]
theorem avg_odd (X : Real M) (n s : N M) : averaged X n (S (ev s)) = ev (average X n s) := by
  rw [averaged,div_odd,lo_cp,hi_cp,show (1:N M) = S 0 from rfl,stretch_s,stretch_zero]
  rfl

theorem avg_step (X : Real M) (n s : N M) :
    ev (ev (average X n s)) ≤ average X n (S s) := by
  have d : Measured (weight X s n) := Scalar.row (weight_scalar X _) _
  have e : Measured (weight X (S s) n) := Scalar.row (weight_scalar X _) _
  have l : Window s (weight X s n) := joinWindow X n s
  have a := integral_mono (F:=fun x => plus (weight X s n x) (weight X s n x))
    (fun r => (d r).add (d r)) e (S s) (fun x => uni_step _ _ _)
  rw [integral_plus d d,integral_next d l] at a
  exact a

theorem avg_bound (X : Real M) (h s : N M) :
    sigma h (fun n => average X n s) ≤ pow (ev s) := by
  have d : Scalar (weight X s) := weight_scalar _ _
  unfold average
  rw [←integral_sum d,ev,pow,stretch_assoc]
  apply ll _ (.inl (integral_const s (pow s)))
  exact integral_mono (Scalar.row (sumD d) h) (constM _) _
    (fun x => uni_bound (join X x) h s)

theorem averaged_semi (X : Real M) : Semimeasure X (averaged X) := by
  refine ⟨averagedPC X,?_,?_,?_⟩
  · intro n
    rw [←ev0,avg_even,average]
    have e : weight X 0 n = (fun _ => 0) := funext fun x => (uni_semi (join X x)).empty n
    rw [e,integral_const,zero_stretch,ev0]
  · intro n t
    obtain ⟨j,rfl|rfl⟩ := parity t
    · rw [avg_even,avg_odd]; exact refl _
    rw [avg_odd,←evS,avg_even]
    exact avg_step X n j
  intro h t
  obtain ⟨j,rfl|rfl⟩ := parity t
  · simp only [avg_even]
    exact avg_bound X h j
  have i := ((averagePC X).read ident (kon j)).1
  simp only [avg_odd]
  unfold ev
  rw [sigma_add i i,pow,stretch_s]
  exact sum_mono (avg_bound X h j) (avg_bound X h j)

end MartinLR.Weighted
