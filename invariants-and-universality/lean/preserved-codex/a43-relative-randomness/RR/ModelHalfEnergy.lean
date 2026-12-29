import RR.ModelBitHalves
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

def term (P : N M → Prop) (k : N M) :=
  square (distance (count (signed P k 1)) (count (signed P k 0)))

theorem termD {U : Γ → N M → Prop} (v : Family A U) (a : Num A i) :
    Num A (fun z => term (U z) (i z)) := by
  have t (b : N M) := countD (P:=fun z => signed (U z) (i z) b)
    (v.and ((bitD (sampleD (Num.norm (V.last A))) a.up).eq (Num.const b)))
  have h := ((t 1).cut (t 0)).add ((t 0).cut (t 1))
  exact timesD h h

theorem term_in (p : LocalPred M P) : Inside (term P) :=
  graph_exists (termD (U:=fun _ => P) (p (Num.norm (V.last _))) (Num.norm (V.root M)))

theorem term_sum {a b c : Fn M} (u : Inside a) (v : Inside b) (w : Inside c)
    (l : ∀ k, k < n → a k ≤ ev (plus (b k) (c k))) :
    accum a n ≤ ev (plus (accum b n) (accum c n)) := by
  apply D.ind (r:=fun t => t ≤ n → accum a t ≤ ev (plus (accum b t) (accum c t)))
    _ _ _ n (refl _)
  · let t := Num.norm (V.root M)
    have h := (accumD v t).add (accumD w t)
    exact (t.le (Num.const _)).imp ((accumD u t).le (h.add h))
  · intro _
    rw [accum_zero u]
    exact zle _
  intro t ih h
  rw [accum_s u,accum_s v,accum_s w,add_swap,double_add]
  exact sum_mono (ih (ll (.inr (next _)) h)) (l t (Sle.mp h))

def BudgetRow (P : N M → Prop) (n : N M) :=
  plus (square (count P)) (accum (term P) n) ≤ stretch (count P) n

theorem combine_halves (p : LocalPred M P) (s : ∀ z, P z → Level (S n) z)
    (u : BudgetRow (half P n 1) n) (v : BudgetRow (half P n 0) n) :
    BudgetRow P (S n) := by
  have t : accum (term P) n ≤
      ev (plus (accum (term (half P n 1)) n) (accum (term (half P n 0)) n)) := by
    apply term_sum (term_in p) (term_in (halfD p _ _)) (term_in (halfD p _ _))
    intro k h
    rw [term,halves_signed p s h,halves_signed p s h]
    exact half_bound _ _ _ _
  have e : plus (square (count P)) (term P n) =
      ev (plus (square (count (half P n 1))) (square (count (half P n 0)))) := by
    rw [term,signed_last p s (.inr rfl),signed_last p s (.inl rfl),halves_count p s,halves]
  rw [BudgetRow,accum_s (term_in p),comm (accum _ _),← add_assoc,e,
    halves_count p s,stretch_s,stretch_add]
  apply ll (monoR _ t)
  rw [← double_add,add_swap]
  exact double_le (sum_mono u v)

end RR.Internal.Energy
