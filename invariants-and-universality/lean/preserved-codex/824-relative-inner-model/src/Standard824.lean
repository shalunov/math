import TruthRules824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
open IU16410
namespace Brief824.Relative
open Syntax
universe u
variable {M : Sets.{u}} (h : ZF M)

/-- External syntax is used only to compare each standard instance. -/
def term (M : Sets.{u}) : Formula → M.obj
  | .mem i j => node M (number M 0) (number M i) (number M j)
  | .eq i j => node M (number M 1) (number M i) (number M j)
  | .bot => node M (number M 0) (number M 0) (number M 0)
  | .imp f g => node M (number M 3) (term M f) (term M g)
  | .all f => node M (number M 4) (term M f) (term M f)
def width : Formula → Nat
  | .mem i j | .eq i j => max i j + 1
  | .bot => 1
  | .imp f g => max (width f) (width g)
  | .all f => width f
def interp (M : Sets.{u}) (P : M.obj → Prop) (s : Nat → M.obj) : Formula → Prop
  | .eq i j => s i = s j
  | .mem i j => M.mem (s i) (s j)
  | .bot => False
  | .imp f g => interp M P s f → interp M P s g
  | .all f => ∀ x, P x → interp M P (push x s) f

def fits (M : Sets.{u}) (s : M.obj) (v : Nat → M.obj) (n : Nat) :=
  ∀ i, i < n → M.atPair s (number M i) (v i)

variable {X s x t : M.obj} {v : Nat → M.obj} {n : Nat}
include h
theorem term_ok (f : Formula) : expression M (term M f) := by
  induction f with
  | mem i j => exact atomic h (.inl rfl) (number_nat h i) (number_nat h j)
  | eq i j => exact atomic h (.inr (.inl rfl)) (number_nat h i) (number_nat h j)
  | bot => exact atomic h (.inl rfl) h.zero_nat h.zero_nat
  | imp _ _ a b => exact imply h a b
  | all _ a => exact quantify h a

theorem fits_push (u : fits M s v n) (r : cons M X s x t) :
    fits M t (push x v) (n+1) := by
  intro i e
  cases i with
  | zero => exact r.2.1
  | succ j => exact (r.2.2 _ (number_nat h j) _).mpr (u j (Nat.lt_of_succ_lt_succ e))

theorem env_prefix (X : M.obj) (v : Nat → M.obj) (n : Nat) (m : ∀ i, i < n → M.mem (v i) X) :
    ∃ s, env M X s ∧ fits M s v n := by
  induction n generalizing v with
  | zero => exact ⟨_,nil_env h X,fun _ e => False.elim (Nat.not_lt_zero _ e)⟩
  | succ n ih =>
    obtain ⟨s,b,f⟩ := ih (fun i => v (i+1)) (fun i e => m _ (Nat.succ_lt_succ e))
    obtain ⟨t,g⟩ := push_env h b (m 0 (Nat.zero_lt_succ _))
    refine ⟨t,g.1,?_⟩
    intro i e
    cases i with
    | zero => exact g.2.1
    | succ j => exact (g.2.2 _ (number_nat h j) _).mpr (f j (Nat.lt_of_succ_lt_succ e))

theorem standard (p : M.obj) (f : Formula) (es : env M X s) (a : fits M s v (width f)) :
    trueAt M X p (term M f) s ↔ interp M (fun x => M.mem x X) v f := by
  induction f generalizing v s with
  | mem i j =>
    have b := true_atom (p := p) h es (.inl rfl) (number_nat h i) (number_nat h j)
      (a i (by simp only [width]; omega)) (a j (by simp only [width]; omega))
    simpa [term,interp,tag_eq h] using b
  | eq i j =>
    have b := true_atom (p := p) h es (.inr (.inl rfl)) (number_nat h i) (number_nat h j)
      (a i (by simp only [width]; omega)) (a j (by simp only [width]; omega))
    simpa [term,interp,tag_eq h] using b
  | bot =>
    have b := true_atom (p := p) h es (.inl rfl) (number_nat h 0) (number_nat h 0)
      (a 0 (by decide)) (a 0 (by decide))
    simpa [term,interp,tag_eq h,h.no_loop] using b
  | imp f g ih jh =>
    rw [term,true_imp h es (term_ok h f) (term_ok h g),interp]
    exact imp_congr (ih es fun i e => a i (by simp only [width]; omega))
      (jh es fun i e => a i (by simp only [width]; omega))
  | all f ih =>
    rw [term,true_all h es (term_ok h f),interp]
    have e : ∀ x t, cons M X s x t → (trueAt M X p (term M f) t ↔
        interp M (fun y => M.mem y X) (push x v) f) :=
      fun _ _ b => ih b.1 fun i e => fits_push h a b i (Nat.lt_succ_of_lt e)
    constructor
    · intro z x m
      obtain ⟨t,b⟩ := push_env h es m
      exact (e _ _ b).mp (z x m t b)
    · exact fun z x m t b => (e _ _ b).mpr (z x m)
end Brief824.Relative
