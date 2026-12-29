import RR.ModelLawBridge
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


def diff (p q : Prop) := ¬(p ↔ q)
def odd (n : N M) := hi (div2 n) = 1
def alt (n : N M) (P : N M → Prop) := odd (tally P n)

theorem toggle_odd (n : N M) : odd (S n) ↔ ¬ odd n := by
  rcases parity n with ⟨j,rfl|rfl⟩
  · simp only [odd,div_odd,div_even,hi_cp,Ne.symm nz,not_false_eq_true]
  rw [← evS]
  simp only [odd,div_odd,div_even,hi_cp,Ne.symm nz,not_true_eq_false]

theorem altD {T : Γ → N M → Prop} (a : Num A i) (v : Family A T) :
    D A (fun z => alt (i z) (T z)) := by
  have t : Num A (fun z => tally (T z) (i z)) :=
    Num.iter (s:=fun z j k => if T z j then S k else k) (Num.const 0) a
      (Num.cond (D.up v) (Num.norm (V.last _)).s (Num.norm (V.last _)))
  exact (((FnV.fixed (compDiv (Null M)).1).call t).hi).eq (Num.const _)

theorem alt_zero (p : LocalPred M P) : ¬alt 0 P := by
  have d : Step (M:=M) (fun j z => if P j then S z else z) :=
    fun j z => Num.cond (p j) z.s z
  rw [alt,tally,iter_zero _ d,odd,← ev0,div_even,hi_cp]
  exact Ne.symm nz

theorem alt_s (p : LocalPred M P) (n : N M) :
    alt (S n) P ↔ diff (alt n P) (P n) := by
  have d : Step (M:=M) (fun j z => if P j then S z else z) :=
    fun j z => Num.cond (p j) z.s z
  unfold alt tally
  rw [iter_succ _ d]
  by_cases a : P n <;> simp [diff,a,toggle_odd]

theorem alt_iff (p : LocalPred M P) (q : LocalPred M Q)
    (h : ∀ x, x < n → (P x ↔ Q x)) : alt n P ↔ alt n Q := by
  apply D.ind (r:=fun i => i ≤ n → (alt i P ↔ alt i Q)) _ _ _ n (refl _)
  · let t := Num.norm (V.root M)
    let w := Num.norm (V.last (base M))
    exact (t.le (Num.const _)).imp ((altD (T:=fun _ => P) t (p w)).iff
      (altD (T:=fun _ => Q) t (q w)))
  · exact fun _ => iff_of_false (alt_zero p) (alt_zero q)
  intro i ih v
  rw [alt_s p,alt_s q,ih (ll (.inr (next _)) v),h i (Sle.mp v)]

theorem diffD (p : LocalPred M P) (q : LocalPred M Q) :
    LocalPred M (fun i => diff (P i) (Q i)) := fun i => ((p i).iff (q i)).neg

theorem diff_swap (p q r s : Prop) :
    diff (diff p q) (diff r s) ↔ diff (diff p r) (diff q s) := by
  by_cases a : p <;> by_cases b : q <;> by_cases c : r <;> simp [diff,a,b,c]

theorem alt_diff (p : LocalPred M P) (q : LocalPred M Q) (n : N M) :
    alt n (fun i => diff (P i) (Q i)) ↔ diff (alt n P) (alt n Q) := by
  have d := @diffD _ _ _ p q
  apply D.ind (r:=fun t => alt t (fun i => diff (P i) (Q i)) ↔
    diff (alt t P) (alt t Q)) _ _ _ n
  · let t := Num.norm (V.root M)
    let w := Num.norm (V.last (base M))
    exact (altD (T:=fun _ i => diff (P i) (Q i)) t (d w)).iff
      (((altD (T:=fun _ => P) t (p w)).iff (altD (T:=fun _ => Q) t (q w))).neg)
  · exact iff_of_false (alt_zero (P:=fun i => diff (P i) (Q i)) d) (fun s => s (iff_of_false (alt_zero p) (alt_zero q)))
  intro t ih
  rw [alt_s (P:=fun i => diff (P i) (Q i)) d,alt_s p,alt_s q,ih,diff_swap]

end RR.Internal.Cubical
