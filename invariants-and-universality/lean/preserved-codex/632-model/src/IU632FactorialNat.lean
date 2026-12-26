import IU632Pattern
import IU632Orbit

/-! Falling factorials in the model's own natural numbers. The product
a*b is the concatenation of b intervals of length a. -/
open IU16410 IU823FO IU823FO.TraceP
noncomputable section
namespace InvariantsUniversality.Chapter6.InternalJ
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ} {f g : Γ → N M}
set_option maxHeartbeats 900000
set_option maxRecDepth 3000

def mulN (a b : N M) := iter 0 (fun _ c => plus c a) b
def ways (n k : N M) := iter 1 (fun i a => mulN a (cut n i)) k

theorem num_mulN (h : Num A f) (k : Num A g) :
    Num A (fun z => mulN (f z) (g z)) :=
  Num.iter (s:=fun z _ c => plus c (f z)) (Num.const _) k
    ((Num.norm (V.last _)).add h.up.up)

theorem num_ways (h : Num A f) (k : Num A g) :
    Num A (fun z => ways (f z) (g z)) :=
  Num.iter (s:=fun z i a => mulN a (cut (f z) i)) (Num.const _) k
    (num_mulN (Num.norm (V.last _)) (h.up.up.cut (Num.norm (V.last _).up)))

private theorem mul_step (a : N M) : Step (fun _ c => plus c a) :=
  fun _ h => h.add (Num.const _)
private theorem ways_step (n : N M) : Step (fun i a => mulN a (cut n i)) :=
  fun i h => num_mulN h ((Num.const n).cut i)

theorem mulN_zero (a : N M) : mulN a 0 = 0 := iter_zero _ (mul_step _)
theorem mulN_succ (a b : N M) : mulN a (S b) = plus (mulN a b) a :=
  iter_succ _ (mul_step _) _
theorem mulN_one (a : N M) : mulN a 1 = a := by
  change mulN a (S 0) = _
  rw [mulN_succ,mulN_zero,zp]
theorem one_mulN (a : N M) : mulN 1 a = a := by
  apply D.ind (r:=fun i => mulN 1 i = i) _ (mulN_zero _) _ a
  · repeat' first | with_reducible apply num_mulN | fo2
  intro i e
  rw [mulN_succ,e]
  exact (ps _ 0).trans (congrArg S (p0 i))

theorem mulN_add (a b c : N M) : mulN a (plus b c) = plus (mulN a b) (mulN a c) := by
  apply D.ind (r:=fun i => mulN a (plus b i) = plus (mulN a b) (mulN a i)) _ _ _ c
  · repeat' first | with_reducible apply num_mulN | fo2
  · rw [p0,mulN_zero,p0]
  intro i e
  rw [ps,mulN_succ,e,mulN_succ,plusAssoc]

theorem mulN_assoc (a b c : N M) : mulN (mulN a b) c = mulN a (mulN b c) := by
  apply D.ind (r:=fun i => mulN (mulN a b) i = mulN a (mulN b i)) _ _ _ c
  · repeat' first | with_reducible apply num_mulN | fo2
  · rw [mulN_zero,mulN_zero,mulN_zero]
  intro i e
  rw [mulN_succ,e,mulN_succ,mulN_add]

theorem ways_zero (n : N M) : ways n 0 = 1 := iter_zero _ (ways_step _)
theorem ways_succ (n k : N M) : ways n (S k) = mulN (ways n k) (cut n k) :=
  iter_succ _ (ways_step _) _
theorem ways_ss (n k : N M) : ways (S n) (S k) = mulN (S n) (ways n k) := by
  apply D.ind (r:=fun i => ways (S n) (S i) = mulN (S n) (ways n i)) _ _ _ k
  · repeat' first | with_reducible apply num_ways | with_reducible apply num_mulN | fo2
  · rw [ways_succ,ways_zero,ways_zero,cut0,mulN_one,one_mulN]
  intro i e
  rw [ways_succ,e,cutss,ways_succ n,mulN_assoc]

theorem ways_three (M : Model.{u}) :
    let three : N M := S (S 1)
    let six := S (S (S three))
    ways three 1 = three ∧ ways three (S 1) = six ∧ ways three three = six := by
  change ways (S (S (S 0))) (S 0) = _ ∧ ways (S (S (S 0))) (S (S 0)) = _ ∧
    ways (S (S (S 0))) (S (S (S 0))) = _
  simp only [ways_ss,ways_zero,mulN_one,mulN_succ,mulN_zero,ps,p0]
  exact ⟨rfl,rfl,rfl⟩

namespace Factorial

theorem mono (a : N M) {i j : N M} (h : i ≤ j) : mulN a i ≤ mulN a j := by
  apply D.ind (r:=fun t => i ≤ t → mulN a i ≤ mulN a t) _ _ _ j h
  · repeat' first | with_reducible apply num_mulN | fo2
  · intro e; rw [anti e (zle _)]; exact refl _
  intro t ih e
  rcases e with e|e
  · rw [e]; exact refl _
  rw [mulN_succ]
  exact ll (ih (ltS.mp e)) (leP _ _)

theorem inside {a i j b : N M} (hi : i < a) (hj : j < b) :
    plus (mulN a j) i < mulN a b := by
  apply tll _ (mono _ (Sle.mpr hj))
  rw [mulN_succ]
  exact strictR _ hi

theorem unique {a i j k l : N M} (hi : i < a) (hk : k < a)
    (e : plus (mulN a j) i = plus (mulN a l) k) : j = l ∧ i = k := by
  have eq : j = l := anti
    ((total j l).resolve_right fun h => ne_of_lt (tll (inside hk h) (leP _ _)) e.symm)
    ((total l j).resolve_right fun h => ne_of_lt (tll (inside hi h) (leP _ _)) e)
  rw [eq] at e
  exact ⟨eq,cancel e⟩

theorem split_mul {a b x : N M} (h : x < mulN a b) :
    ∃ i j, i < a ∧ j < b ∧ x = plus (mulN a j) i := by
  apply D.ind (r:=fun t => x < mulN a t → ∃ i j, i < a ∧ j < t ∧
    x = plus (mulN a j) i) _ _ _ b h
  · repeat' first | with_reducible apply num_mulN | fo2
  · rw [mulN_zero]; exact fun e => (lt0 _ e).elim
  intro t ih e
  rw [mulN_succ] at e
  rcases split_sum _ _ _ e with r|⟨i,hi,r⟩
  · obtain ⟨i,j,hi,hj,p⟩ := ih r
    exact ⟨_,_,hi,ltS.mpr (.inr hj),p⟩
  · exact ⟨i,t,hi,next _,r⟩

end Factorial
end InvariantsUniversality.Chapter6.InternalJ
