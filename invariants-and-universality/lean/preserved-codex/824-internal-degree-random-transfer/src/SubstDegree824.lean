import Compute824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
open IU16410
namespace Brief824.Degree
open Syntax Indexed UnionCode Approx Run
universe u
variable {M : Sets.{u}} (h : ZF M)

variable {F G : Family M}
theorem select_diagonal (a : coded F) : coded (fun c i => F c (pair h i i)) := by
  have r : RelIn M (fun i k => k = pair h i i) := by
    refine rel_by h _ (Syntax.index 3 1 1 0) (fun _ => M.omega) ?_
    intro i k _
    rw [index_ok h _ _ _ _ _ rfl]
    exact ⟨fun t => Subtype.ext (Address.index_unique h t (Indexed.index h i i)),
      fun e => e.symm ▸ Indexed.index h i i⟩
  refine recode (some_of h a r) ?_
  intro c i
  simp only [any,exists_eq_left]

def Output (M : Sets.{u}) := ∀ c : Context M, O M → c.B.obj
def produces (z : Output M) := ∀ c i, real c.B (z c i)
def encoded (z : Output M) := coded (matrix h (fun c i k => onBit c.B (z c i) (num c k)))

theorem realize_matrix (a : coded F) :
    ∃ z : Output M, produces z ∧ encoded h z ∧
      ∀ c i n, F c (pair h i n) ↔ onBit c.B (z c i) (num c n) := by
  let z : Output M := fun c i => Classical.choose (slice_real h a c i)
  have r (c : Context M) (i : O M) := Classical.choose_spec (slice_real h a c i)
  refine ⟨z,fun c i => (r c i).1,?_,fun c i => (r c i).2⟩
  refine split_index h a ?_
  intro c i k
  rw [mat_ok]
  exact (r c i).2 k

theorem substitute {x y : Output M} (rx : produces x) (ry : produces y)
    (a : encoded h x) (b : encoded h y) (s : coded F) :
    coded (fun c i => F (inputs c (rx c i) (ry c i)) i) := by
  let P := fun (c : Context M) i k => F (inputs c (rx c i) (ry c i)) k
  have v : coded (matrix h P) := by
    refine replace_inputs h s a b ?_
    intro c i
    exact ⟨_,_,rx c i,ry c i,mat_ok h _ c i,mat_ok h _ c i,fun k => (mat_ok h P c i k).symm⟩
  exact recode (select_diagonal h v) fun c i => mat_ok h P c i i
end Brief824.Degree
