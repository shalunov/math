import IU881Search
/-! Read the executable clause at a program row. No well-formed
program is assumed outside a successful execution. -/
open IU16410 IU823FO Classical
noncomputable section
namespace IU881.Freeze
open IU881.Shift
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3600000
set_option maxRecDepth 5000
variable {Γ : Type u} {A : Ctx M Γ} {f g h : Γ → M.obj}
  {r s : Γ → Real M} {i j : Γ → N M}
variable {P Q R X Y O t w u v I J a b F H : M.obj} {k n m l : N M}

open IU821FO Computes
variable {p c y : Real M} {o G L B F' f' g' h' : Fn M}

open IU823FO.Machine (Row)

theorem pair_code {a b c d : N M} : cp a b = cp c d ↔ a = c ∧ b = d :=
  ⟨cp_inj,by rintro ⟨rfl,rfl⟩; rfl⟩

theorem succ_code {a b : N M} : S a = S b ↔ a = b :=
  ⟨injS,congrArg S⟩

macro "decode_instruction" c:term : tactic => `(tactic|
  (intro hrow
   have one : (1 : N $c) = S 0 := rfl
   have zeroS (i : N $c) : (0 : N $c) ≠ S i := Ne.symm (sn _)
   rcases hrow with ⟨e,w⟩|⟨e,w⟩|⟨x,e,w⟩|
    ⟨x,_,⟨e,w⟩|⟨e,w⟩|⟨e,w⟩|⟨e,w⟩⟩|
    ⟨x,y,_,_,⟨e,w⟩|⟨e,w⟩|⟨e,w⟩⟩|⟨x,y,z,_,_,_,e,w⟩ <;>
    simp only [pair_code,one,succ_code,sn,zeroS,true_and,false_and] at e
   all_goals
     first | exact w | (rw [e.1,e.2.1,e.2.2]; exact w) |
       (rw [e.1,e.2]; exact w) | (rw [e]; exact w)))

variable {t : Fn M}

theorem op0 :
    Row o F n (cp 0 0) t →
    t = o := by
  decode_instruction M

theorem op1 :
    Row o F n (cp 1 0) t →
    t = id := by
  decode_instruction M

theorem op2 (a : N M) :
    Row o F n (cp (S 1) a) t →
    t = fun _ => a := by
  decode_instruction M

theorem op3 (j : N M) :
    Row o F n (cp (S (S 1)) j) t →
    t = fun i => S (Machine.entry M F j i) := by
  decode_instruction M

theorem op4 (j : N M) :
    Row o F n (cp (S (S (S 1))) j) t →
    t = fun i => lo (Machine.entry M F j i) := by
  decode_instruction M

theorem op5 (j : N M) :
    Row o F n (cp (S (S (S (S 1)))) j) t →
    t = fun i => hi (Machine.entry M F j i) := by
  decode_instruction M

theorem op6 (j : N M) :
    Row o F n (cp (S (S (S (S (S 1))))) j) t →
    ∀ i, Machine.entry M F j (cp i (t i)) = 0 ∧ ∀ k, k < t i → Machine.entry M F j (cp i k) ≠ 0 := by
  decode_instruction M

theorem op7 (j k : N M) :
    Row o F n (cp (S (S (S (S (S (S 1)))))) (cp j k)) t →
    t = fun i => Machine.entry M F j (Machine.entry M F k i) := by
  decode_instruction M

theorem op8 (j k : N M) :
    Row o F n (cp (S (S (S (S (S (S (S 1))))))) (cp j k)) t →
    t = fun i => cp (Machine.entry M F j i) (Machine.entry M F k i) := by
  decode_instruction M

theorem op9 (j k : N M) :
    Row o F n (cp (S (S (S (S (S (S (S (S 1)))))))) (cp j k)) t →
    t = fun i => iter (Machine.entry M F j (lo i)) (fun a b => Machine.entry M F k (cp (lo i) (cp a b))) (hi i) := by
  decode_instruction M

theorem op10 (j k l : N M) :
    Row o F n (cp (S (S (S (S (S (S (S (S (S 1))))))))) (cp j (cp k l))) t →
    t = fun i => if Machine.entry M F j i = 0 then Machine.entry M F k i else Machine.entry M F l i := by
  decode_instruction M

end IU881.Freeze
