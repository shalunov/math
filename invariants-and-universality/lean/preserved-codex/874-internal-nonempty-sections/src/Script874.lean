import ValuesLink874
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1100000
set_option maxRecDepth 4000
open IU16410 IU823FO Classical
noncomputable section
universe u
namespace IU874.Link
variable {B : Model.{u}} {Γ : Type u} {A : Ctx B Γ}
variable {p q : Fn B} {n : N B}

def act (fst : Bool) (s p : Fn B) (i h : N B) : N B :=
  if fst then s (cp i h) else s (cp (cp i h) (p i))
def advance (fst : Bool) (s p : Fn B) (i h : N B) : N B :=
  if fst then cp h (cp (act fst s p i h) (p i))
  else cp h (cp (p i) (act fst s p i h))
def memory (fst : Bool) (s p : Fn B) := iter 0 (advance fst s p)
def send (fst : Bool) (s p : Fn B) (i : N B) := act fst s p i (memory fst s p i)

variable {s : Fn B}
theorem act_d {u : Γ → Fn B} {i h : Γ → N B} (fst : Bool)
    (hs : Inside s) (d : FnV A u) (a : Num A i) (b : Num A h) :
    Num A (fun t => act fst s (u t) (i t) (h t)) := by
  cases fst
  · exact (FnV.fixed hs).call ((a.cp b).cp (d.call a))
  · exact (FnV.fixed hs).call (a.cp b)

theorem advance_d {u : Γ → Fn B} {i h : Γ → N B} (fst : Bool)
    (hs : Inside s) (d : FnV A u) (a : Num A i) (b : Num A h) :
    Num A (fun t => advance fst s (u t) (i t) (h t)) := by
  cases fst
  · exact b.cp ((d.call a).cp (act_d false hs d a b))
  · exact b.cp ((act_d true hs d a b).cp (d.call a))

theorem memory_d {u : Γ → Fn B} {i : Γ → N B} (fst : Bool)
    (hs : Inside s) (d : FnV A u) (a : Num A i) :
    Num A (fun t => memory fst s (u t) (i t)) :=
  Num.iter (s:=fun t => advance fst s (u t)) (Num.const 0) a
    (advance_d fst hs d.up.up (Num.norm (V.last _).up) (Num.norm (V.last _)))

theorem send_d {u : Γ → Fn B} (fst : Bool) (hs : Inside s) (d : FnV A u) :
    FnV A (fun t => send fst s (u t)) :=
  let i := Num.norm (V.last A)
  act_d fst hs d.up i (memory_d fst hs d.up i)

theorem send_in (fst : Bool) (hs : Inside s) (hp : Inside p) :
    Inside (send fst s p) :=
  (send_d (A:=base B) fst hs (FnV.fixed hp)).internal B.empty

theorem adv_step (fst : Bool) (hs : Inside s) (hp : Inside p) :
    Step (advance fst s p) := fun a b => advance_d fst hs (FnV.fixed hp) a b

theorem mem_in (fst : Bool) (hs : Inside s) (hp : Inside p) :
    Inside (memory fst s p) := graph_exists (memory_d fst hs (FnV.fixed hp) (Num.norm (V.root _)))

theorem send_first (hs : Inside s) (hp : Inside p) (i : N B) :
    send true s p i = s (cp i (history (send true s p) p i)) := by
  have k : Step (advance true s p) := adv_step true hs hp
  rw [hist_calc (send_in true hs hp) hp (mem_in true hs hp) (iter_zero _ k) (iter_succ _ k) i]
  rfl

theorem send_second (hs : Inside s) (hp : Inside p) (i : N B) :
    send false s p i = s (cp (cp i (history p (send false s p) i)) (p i)) := by
  have k : Step (advance false s p) := adv_step false hs hp
  rw [hist_calc hp (send_in false hs hp) (mem_in false hs hp) (iter_zero _ k) (iter_succ _ k) i]
  rfl

theorem memory_agree (fst : Bool) (hs : Inside s) (hp : Inside p) (hq : Inside q)
    (e : ∀ j, j < n → p j = q j) : memory fst s p n = memory fst s q n := by
  have a : Step (advance fst s p) := adv_step fst hs hp
  have b : Step (advance fst s q) := adv_step fst hs hq
  refine D.ind (r:=fun i => i ≤ n → memory fst s p i = memory fst s q i)
    ?_ (fun _ => (iter_zero _ a).trans (iter_zero _ b).symm) ?_ n (refl _)
  · have k := Num.norm (V.root B)
    exact (k.le (Num.const _)).imp ((memory_d fst hs (FnV.fixed hp) k).eq
      (memory_d fst hs (FnV.fixed hq) k))
  · intro i ih l
    have u := Sle.mp l
    unfold memory at *
    rw [iter_succ _ a,iter_succ _ b,ih (le_of_lt u)]
    simp only [advance,act,e i u]

#print axioms send_first
#print axioms send_second
#print axioms memory_agree
end IU874.Link
