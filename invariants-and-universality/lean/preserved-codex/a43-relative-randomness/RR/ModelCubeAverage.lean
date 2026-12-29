import RR.ModelCubeShift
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

theorem sum_compare (v : Inside f) (w : Inside g) (p : LocalPred M P)
    (r : ∀ i, i < l → f i ≤ m) (s : ∀ i, i < l → ¬P i → f i = g i) :
    accum f l ≤ plus (accum g l) (times m (tally P l)) := by
  have d : Step (M:=M) (fun j z => if P j then S z else z) :=
    fun j z => Num.cond (p j) z.s z
  apply D.ind (r:=fun h => h ≤ l → accum f h ≤ plus (accum g h) (times m (tally P h)))
    _ _ _ l (refl _)
  · have a := Num.norm (V.root M)
    exact (a.le (Num.const _)).imp ((accumD v a).le
      ((accumD w a).add (timesD (Num.const _)
        (Lottery.tallyD (P:=fun _ => P) (p (Num.norm (V.last _))) a))))
  · intro _;rw [accum_zero v];exact zle _
  intro i h b
  rw [accum_s v,accum_s w,tally,iter_succ _ d]
  have a := h (ll (.inr (next _)) b)
  by_cases e : P i
  · rw [ite_eq_left e,times_s,add_swap]
    exact sum_mono a (ll (r i (Sle.mp b)) (leQ _ _))
  rw [ite_eq_right e,s i (Sle.mp b) e,add_assoc,comm (g i),← add_assoc]
  exact monoL _ a

def response (f : Fn M) (d n x i t : N M) :=
  f (cp (rounded d n x t) i)

def average (f : Fn M) (d n x i : N M) :=
  accum (response f d n x i) (pow n)

def MapsBox (f : Fn M) (d m : N M) :=
  ∀ x, Box d m x → ∀ i, i < d → f (cp x i) ≤ m

theorem responseD (v : Inside f) (d n : N M) (u : Num A i) (w : Num A j) :
    FnV A (fun z => response f d n (i z) (j z)) :=
  (FnV.fixed v).call ((roundedD _ _ u.up (Num.norm (V.last _))).cp w.up)

theorem response_in (v : Inside f) (d n x i : N M) : Inside (response f d n x i) :=
  graph_exists ((FnV.fixed v).call ((roundedD _ _ (Num.const _) (Num.norm (V.root _))).cp
    (Num.const _)))

theorem averageD (v : Inside f) (d n : N M) (u : Num A i) (w : Num A j) :
    Num A (fun z => average f d n (i z) (j z)) :=
  accum_param (Num.const _) (responseD v _ _ u w)

theorem response_cap (f₀ : MapsBox f d m) (c : cell d (stretch m n) x)
    (h : a < d) (t : N M) (b : t < pow n) : response f d n x a t ≤ m :=
  f₀ _ (rounded_box c b) a h

theorem average_cap (v : Inside f) (f₀ : MapsBox f d m) (c : cell d (stretch m n) x)
    (h : a < d) : average f d n x a ≤ stretch m n := by
  rw [← times_pow,times_comm]
  exact sum_sub (response_in v _ _ _ _) (const_in _) (response_cap f₀ c h)

theorem average_compare (v : Inside f) (f₀ : MapsBox f d m)
    (c : cell d (stretch m n) y) (h : a < d) (p : Subcell d x y) (q : Subcell d x z) :
    average f d n y a ≤ plus (average f d n z a) (times m d) := by
  have e : LocalPred M (Breaks n x d) := fun t => breaksD _ _ (Num.const _) t
  refine ll (sum_compare (response_in v _ _ _ _) (response_in v _ _ _ _) e
    (response_cap f₀ c h) ?_) (monoR _ ?_)
  · intro t b u
    unfold response
    rw [same_rounded p b u,same_rounded q b u]
  rw [times_comm,times_comm m]
  exact times_mono (few_breaks _ _ _) _

end RR.Internal.Cubical
