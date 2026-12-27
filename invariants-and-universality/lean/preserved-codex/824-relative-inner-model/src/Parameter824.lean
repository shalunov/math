import Reflect824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
open IU16410
namespace Brief824.Relative
open Syntax
universe u
variable {M : Sets.{u}} (h : ZF M)

def rename : Formula → (Nat → Nat) → Formula
  | .eq i j,r => .eq (r i) (r j)
  | .mem i j,r => .mem (r i) (r j)
  | .bot,_ => .bot
  | .imp f g,r => .imp (rename f r) (rename g r)
  | .all f,r => .all (rename f (push 0 (fun i => r i + 1)))

theorem rename_ok (P : M.obj → Prop) (f : Formula) (r : Nat → Nat) (v : Nat → M.obj) :
    interp M P v (rename f r) ↔ interp M P (fun i => v (r i)) f := by
  induction f generalizing r v with
  | eq | mem | bot => exact Iff.rfl
  | imp _ _ a b => exact imp_congr (a r v) (b r v)
  | all f ih =>
    rw [rename,interp,interp]
    refine forall_congr' fun x => imp_congr_right fun _ => ?_
    rw [ih]
    have e : (fun i => push x v (push 0 (fun i => r i + 1) i)) =
        push x (fun i => v (r i)) := by funext i; cases i <;> rfl
    rw [e]

theorem interp_agree (P : M.obj → Prop) (f : Formula) {s t : Nat → M.obj}
    (u : ∀ i, i < width f → s i = t i) : interp M P s f ↔ interp M P t f := by
  induction f generalizing s t with
  | eq i j =>
    rw [interp,interp,u i (by simp only [width];omega),u j (by simp only [width];omega)]
  | mem i j =>
    rw [interp,interp,u i (by simp only [width];omega),u j (by simp only [width];omega)]
  | bot => exact Iff.rfl
  | imp _ _ a b =>
    exact imp_congr (a fun i e => u i (by simp only [width];omega))
      (b fun i e => u i (by simp only [width];omega))
  | all f ih =>
    rw [interp,interp]
    refine forall_congr' fun x => imp_congr_right fun _ => ih ?_
    intro i m
    cases i with
    | zero => rfl
    | succ j => exact u _ (Nat.lt_of_succ_lt m)

theorem interp_both (P : M.obj → Prop) (v : Nat → M.obj) (f g : Formula) :
    interp M P v (both f g) ↔ interp M P v f ∧ interp M P v g := by
  simp only [both,neg,interp]
  grind

theorem interp_some (P : M.obj → Prop) (v : Nat → M.obj) (f : Formula) :
    interp M P v (someQ f) ↔ ∃ x, P x ∧ interp M P (push x v) f := by
  simp only [someQ,neg,interp]
  grind

variable {p A : M.obj}
include h
theorem fit_stage (s : Nat → M.obj) (ms : ∀ i, inside M p (s i)) (ma : inside M p A) (n : Nat) :
    ∃ a X, M.Ordinal a ∧ level M p a X ∧ M.mem A X ∧ ∀ i, i < n → M.mem (s i) X := by
  induction n with
  | zero =>
    obtain ⟨a,X,o,l,m⟩ := ma
    exact ⟨_,_,o,l,m,fun _ e => False.elim (Nat.not_lt_zero _ e)⟩
  | succ n ih =>
    obtain ⟨a,X,o,l,m,v⟩ := ih
    obtain ⟨b,Y,r,k,w,t⟩ := common_level h (level_inside h o l) (ms n)
    have e := transitive h r k _ w
    refine ⟨_,_,r,k,e _ m,?_⟩
    intro i u
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ u) with z|rfl
    · exact e _ (v i z)
    · exact t

theorem accommodate (f : Formula) (s : Nat → M.obj) (ms : ∀ i, inside M p (s i))
    (ma : inside M p A) (n : Nat) :
    ∃ a X, ∃ t : Nat → M.obj, M.Ordinal a ∧ level M p a X ∧ M.mem A X ∧ (∀ i, M.mem (t i) X) ∧
      (∀ i, i < n → s i = t i) ∧ adequate M p X f := by
  obtain ⟨a,X,o,l,m,v⟩ := fit_stage h s ms ma n
  obtain ⟨b,Y,r,u,k,y⟩ := adequate_exists h p f o
  have e := monotone h o r (r.1 _ u) l k
  refine ⟨_,_,fun i => if i < n then s i else A,r,k,e _ m,?_,?_,y⟩
  · intro i
    dsimp only
    split
    · exact e _ (v i ‹_›)
    · exact e _ m
  · exact fun _ d => (ite_eq_left d).symm

theorem build_inside {a X : M.obj} (o : M.Ordinal a) (l : level M p a X)
    (f : Formula) (v : Nat → M.obj) (t : ∀ i, M.mem (v i) X) :
    ∃ y, inside M p y ∧ ∀ u, M.mem u y ↔ M.mem u X ∧ interp M (fun x => M.mem x X) (push u v) f := by
  obtain ⟨s,m,e⟩ := env_prefix h X v (width f) (fun i _ => t i)
  obtain ⟨y,b⟩ := extension h p X (term M f) s
  obtain ⟨Y,z⟩ := level_exists h p _ (h.succ_ord o)
  refine ⟨y,⟨_,_,h.succ_ord o,z,(next h o l z y).mpr ⟨_,_,term_ok h f,m,b⟩⟩,?_⟩
  intro u
  rw [b]
  refine and_congr_right fun a => ?_
  have g : ∀ w, cons M X s u w → (trueAt M X p (term M f) w ↔
      interp M (fun x => M.mem x X) (push u v) f) :=
    fun w d => standard h p f d.1 fun i c => fits_push h e d i (Nat.lt_succ_of_lt c)
  constructor
  · intro r
    obtain ⟨w,q⟩ := push_env h m a
    exact (g _ q).mp (r w q)
  · exact fun r w q => (g w q).mpr r
end Brief824.Relative
