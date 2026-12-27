import IU882FairBoundary
import J821Statement
open IU823FO IU16410 IU882 Classical
noncomputable section
namespace IU882.Fair
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 1800000
set_option maxRecDepth 3500
variable {Γ : Type u} {A : Ctx M Γ} {a b c d : Γ → N M}
variable {p q f : Fn M} {x y z : Real M} {r t : Γ → Real M}

open IU821FO
variable {n k w : N M} {s : M.obj}

theorem finitePart (n : N M) : M.sub n.v M.omega := by
  apply D.ind (r:=fun j => M.sub j.v M.omega) _ (fun _ k => (M.empty_spec _ k).elim) _ n
  · apply dSub <;> fd
  intro i h x e
  obtain ⟨y,b,c⟩ := (M.union_spec _ _).mp e
  rcases (M.pair_spec _ _ _).mp b with rfl|rfl
  · exact h x c
  · rw [((M.pair_spec _ _ _).mp c).elim id id]; exact i.ok

def segment (k w : N M) := tape fun i => if i < k then look w i else 0
def spelling (k : N M) (s : M.obj) := Cyl (view M s) k

theorem dSegment (h : Num A a) (l : Num A b) : RV A (fun i => segment (a i) (b i)) := by
  apply FnV.tape; unfold FnV; fw
theorem dSpell {s : Γ → M.obj} (h : Num A a) (l : V A s) :
    Num A (fun i => spelling (a i) (s i)) := Num.tab h (RV.view l).bit

theorem seg_spec (k w i : N M) :
    M.mem i.v (segment k w).v ↔ i < k ∧ look w i ≠ 0 := by
  have h : Inside (fun i => if i < k then look w i else 0) := graph_exists (by fw)
  rw [segment,h.spec.2]
  by_cases t : i < k <;> simp [t]
theorem seg_sub (k w : N M) : M.sub (segment k w).v k.v := by
  intro x h
  exact ((seg_spec k w ⟨x,(segment k w).sub x h⟩).mp h).1

theorem segAgree (k : N M) (x : Real M) : Baire.agree k x (segment k (Cyl x k)) := by
  intro i h
  have e : Inside (fun j => if j < k then look (Cyl x k) j else 0) := graph_exists (by fw)
  rw [segment,e.bit_tape,ite_eq_left h,Cyl,look_tab (bitIn x) h,bit_bool]

theorem sameWord (h : Baire.agree k x y) : Cyl x k = Cyl y k := by
  suffices stack (bit x) k = stack (bit y) k from congrArg (cp k) this
  apply D.ind (r:=fun j => Baire.agree j x y → stack (bit x) j = stack (bit y) j) _ _ _ k h
  · unfold stack bit
    repeat' first | with_reducible apply Baire.dAgree | fo7
  · intro _
    unfold stack
    rw [iter_zero _ (s:=fun i w => cp (bit x i) w) (fun i w => ((RV.const x).bit.call i).cp w),
        iter_zero _ (s:=fun i w => cp (bit y i) w) (fun i w => ((RV.const y).bit.call i).cp w)]
  · intro j ih a
    rw [stack_s (bitIn x),stack_s (bitIn y),a j (next _),ih (a.mono (le_of_lt (next _)))]

theorem toWord (h : Level k w) : spelling k (segment k w).v = w := by
  obtain ⟨x,rfl⟩ := h
  rw [spelling,view_eq]
  exact sameWord (segAgree k x).symm

theorem fromWord (h : M.sub s k.v) : (segment k (spelling k s)).v = s := by
  let x : Real M := ⟨s,fun i a => finitePart k i (h i a)⟩
  change (segment k (spelling k x.v)).v = x.v
  apply congrArg Real.v
  rw [spelling,view_eq]
  apply Real.by_mem
  intro i
  by_cases t : i < k
  · have e := segAgree k x i t
    unfold bit at e
    by_cases a : M.mem i.v x.v <;> by_cases b : M.mem i.v (segment k (Cyl x k)).v <;>
      simp [a,b,nz,Ne.symm nz] at e ⊢
  exact iff_of_false (fun e => t (seg_sub k _ i.v e)) (fun e => t (h i.v e))
end IU882.Fair
