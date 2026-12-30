import FirstJump.Internal.Estimates.Content
import RR.ModelIndicator
import RR.ModelScaling

/-! Internal finite Fubini and integration of a fiber bound.
No external Finset or external induction over a model length is used. -/
open IU16410 IU823FO IU821FO
noncomputable section
namespace FirstJump.Internal.Estimates
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
open IU8111 IU8114 RR.Internal.Listing.Lottery
open RR.Internal.Listing.Lottery.Shift
open RR.Internal.Listing.Lottery.Shift.Energy

def Matrix (f : N M → N M → N M) : Prop :=
  ∀ {Γ : Type u} {A : Ctx M Γ} {I J : Γ → N M}, Num A I → Num A J →
    Num A (fun z => f (I z) (J z))

variable {f : N M → N M → N M} {a b : Fn M} {n m j k : N M}

theorem Matrix.row (h : Matrix f) (i : N M) : Inside (f i) :=
  graph_exists (h (Num.const _) (Num.norm (V.root M)))

theorem Matrix.flip (h : Matrix f) : Matrix (fun i j => f j i) := fun i j => h j i

theorem Matrix.total (h : Matrix f) (m : N M) : Inside (fun i => sigma m (f i)) :=
  graph_exists (sigmaD (F:=fun z => f (asN M z)) (Num.const m)
    (h (Num.norm (V.root M)).up (Num.norm (V.last _))))

theorem interchange (h : Matrix f) (n m : N M) :
    sigma n (fun i => sigma m (f i)) = sigma m (fun j => sigma n (fun i => f i j)) := by
  let g (n j) := sigma n (fun i => f i j)
  have w : Matrix g := fun {_ _ _ J} a b =>
    sigmaD (F:=fun z i => f i (J z)) a (h (Num.norm (V.last _)) b.up)
  apply D.ind (r:=fun k => sigma k (fun i => sigma m (f i)) = sigma m (g k)) _ _ _ n
  · let i := Num.norm (V.root M)
    exact (sigmaD i (FnV.fixed (h.total m))).eq
      (sigmaD (F:=fun z => g (asN M z)) (Num.const _) (w i.up (Num.norm (V.last _))))
  · have t : g 0 = fun _ => 0 := funext fun j => sigma0 (Matrix.row (f:=fun a b => f b a) (fun i j => h j i) j)
    rw [sigma0 (h.total m),t]
    exact (times_zero m).symm
  intro i ih
  have e : g (S i) = fun j => plus (g i j) (f i j) :=
    funext fun j => sigmaS (Matrix.row (f:=fun a b => f b a) (fun i j => h j i) j) i
  rw [sigmaS (h.total m),ih,e,sigma_add (w.row i) (h.row i)]

theorem sigma_stretch (h : Inside a) (m k : N M) :
    sigma m (fun i => stretch (a i) k) = stretch (sigma m a) k := by
  simpa only [power_left] using sigma_times (pow k) h m

theorem singleton_sum (j x n : N M) (l : j < n) :
    sigma n (fun i => if j = i then x else 0) = x := by
  let g := fun i => if j = i then x else 0
  have h : Inside g := graph_exists (Num.cond ((Num.const j).eq (Num.norm (V.root M)))
    (Num.const _) (Num.const _))
  apply D.ind (r:=fun i => j < i → sigma i g = x) _ _ _ n l
  · let i := Num.norm (V.root M)
    exact ((Num.const _).lt i).imp ((sigmaD i (FnV.fixed h)).eq (Num.const _))
  · intro e; exact (lt0 _ e).elim
  intro i ih e
  rw [sigmaS h]
  rcases ltS.mp e with e|e
  · subst i
    have zero : sigma j g = 0 :=
      (sigma_eq h (inside_const 0) (fun _ v => ite_eq_right (Ne.symm (ne_of_lt v)))).trans (times_zero _)
    simp [zero,g]
  simp [ih e,g,ne_of_lt e]

theorem sigma_weight (p : N M → Prop) (d : LocalPred M p) (n v : N M) :
    sigma n (fun i => if p i then v else 0) =
      times (sigma n (fun i => if p i then 1 else 0)) v := by
  have t : Inside (fun i => if p i then 1 else (0:N M)) :=
    graph_exists (Num.cond (d (Num.norm (V.root M))) (Num.const _) (Num.const _))
  rw [times_comm,←sigma_times v t]
  apply congrArg (sigma n)
  funext i
  split
  · exact (times_one _).symm
  exact (times_zero _).symm

end FirstJump.Internal.Estimates
