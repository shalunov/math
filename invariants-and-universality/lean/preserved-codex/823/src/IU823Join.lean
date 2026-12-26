import IU823Real
open IU16410
noncomputable section
namespace IU823FO
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 450000
set_option maxRecDepth 2500
variable {Γ Δ : Type u} {A : Ctx M Γ} {B : Ctx M Δ}
variable {p q : Γ → Prop} {f g : Γ → M.obj} {i j k : Γ → N M}

def toggle (_ p : N M) := if hi p = 0 then cp (lo p) 1 else cp (S (lo p)) 0
def div2 (i : N M) := iter (cp 0 0) toggle i
theorem div_step (i : N M) : div2 (S i) = toggle i (div2 i) :=
  iter_succ _ (by intro Γ A i j h k; unfold toggle; fd) _
theorem div_even (n : N M) : div2 (ev n) = cp n 0 := by
  apply D.ind (r:=fun n => div2 (ev n) = cp n 0) _ _ _ n
  · unfold ev div2 toggle; fx
  · rw [ev0,div2,iter_zero _ (by intro Γ A i j h k; unfold toggle; fd)]
  · intro i h
    rw [evS,div_step,div_step,h]
    simp only [toggle,lo_cp,hi_cp,ite_true,ite_eq_right nz]
theorem div_odd (n : N M) : div2 (S (ev n)) = cp n 1 := by
  rw [div_step,div_even]; simp only [toggle,lo_cp,hi_cp,ite_true]

def inter (r s : Real M) (i : N M) :=
  if hi (div2 i) = 0 then bit r (lo (div2 i)) else bit s (lo (div2 i))
theorem compDiv (o : Fn M) : Computes o div2 := by
  open Computes in
    exact loop (s:=fun _ => toggle) ident (kon _) (ident.right.right.right.ifz
      (ident.right.right.left.pair (kon _)) (ident.right.right.left.succ.pair (kon _)))
theorem interSpec (r s : Real M) : Join r s (tape (inter r s)) := by
  have u : Inside (inter r s) := by
    have h := (compDiv (bit r)).1
    obtain ⟨f,e⟩ := h.repr
    obtain ⟨g,l⟩ := (bitIn r).repr
    obtain ⟨k,w⟩ := (bitIn s).repr
    unfold inter
    rw [e,l,w]
    apply graph_exists; fd
  intro i
  change bit _ (ev i) = _ ∧ bit _ (S (ev i)) = _
  simp only [u.bit_tape,inter,div_even,div_odd,hi_cp,lo_cp,ite_true,ite_eq_right nz,bit_bool,and_self]

theorem join_eq (r s : Real M) : join r s = tape (inter r s) := by
  apply pick_spec (p:=Join r s) (interSpec r s)
  intro t h; apply Real.by_bit
  intro i
  rcases parity i with ⟨j,rfl|rfl⟩
  · exact (h j).1.trans ((interSpec r s j).1.symm)
  · exact (h j).2.trans ((interSpec r s j).2.symm)

theorem join_spec (r s : Real M) : Join r s (join r s) := by
  rw [join_eq]; exact interSpec _ _
theorem join_l (r s : Real M) : TLe r (join r s) :=
  let i := Computes.ident (o:=bit (join r s))
  ((Computes.self (bitIn (join r s))).ap (i.add i)).cong (fun j => (join_spec r s j).1)
theorem join_r (r s : Real M) : TLe s (join r s) :=
  let i := Computes.ident (o:=bit (join r s))
  ((Computes.self (bitIn (join r s))).ap (i.add i).succ).cong (fun j => (join_spec r s j).2)
theorem join_le {r s t : Real M} (h : TLe r t) (u : TLe s t) : TLe (join r s) t := by
  have d := compDiv (bit t)
  apply (d.right.ifz (Computes.ap h d.left) (Computes.ap u d.left)).cong
  intro i
  rcases parity i with ⟨j,rfl|rfl⟩
  · simp only [div_even,lo_cp,hi_cp,ite_true]; exact (join_spec r s j).1.symm
  · simp only [div_odd,lo_cp,hi_cp,ite_eq_right nz]; exact (join_spec r s j).2.symm

theorem xor_le (r s t : Real M) (e : ∀ i, bx (bit r i) (bit s i) = bit t i) :
    TLe t (join r s) :=
  (Computes.bx (join_l r s) (join_r r s)).cong e

/-- A single subset of the internal omega codes a total strategy. -/
def codeFn (s : Fn M) (i : N M) : N M := if s (lo i) = hi i then 1 else 0
def code (s : Fn M) := tape (codeFn s)
theorem codeRead {s : Fn M} (h : Inside s) {r : Real M} (e : TLe (code s) r) :
    Computes (bit r) s := by
  have q : Inside (codeFn s) := by
    obtain ⟨f,rfl⟩ := h.repr
    apply graph_exists; unfold codeFn; fd
  apply (Computes.ifz e (Computes.kon 1) (Computes.kon 0)).search
  intro i
  unfold code
  constructor
  · simp only [q.bit_tape,codeFn,lo_cp,hi_cp,ite_true,b1,ite_eq_right nz]
  · intro j hj
    simp only [q.bit_tape,codeFn,lo_cp,hi_cp,ite_eq_right (Ne.symm (ne_of_lt hj)),b0,ite_true]
    exact nz
end IU823FO
