import IU632BlocksRun
import IU632Concat

/-! Realize all selectors on the same block tree in the image of the reduction. -/
namespace InvariantsUniversality.Chapter6.InternalJ
open IU823FO Classical
noncomputable section
universe u
variable {M : Model.{u}} {H : Real M → Real M}
set_option maxHeartbeats 800000
set_option maxRecDepth 3000

namespace Blocks

def Follows (H : Real M → Real M) (r x : Real M) :=
  ∀ i, Fits (run H i) (run H (S i)) x ∧ bit x (mid (run H i)) = bit r i

theorem select (h : Acts H)
    (w : ∀ i, Good H (run H i) ∧ Extends H (run H i) (run H (S i))) (r : Real M) :
    ∃ x : Real M, Follows H r x := by
  have hn : Inside (fun i => left (run H i)) := by
    rw [← (run_inside h).graph.fun_eq]
    apply graph_exists
    unfold left
    fd
  have hm : Inside (fun i => mid (run H i)) := by
    rw [← (run_inside h).graph.fun_eq]
    apply graph_exists
    unfold mid
    fd
  have hu : Inside (fun i => word (run H i)) := by
    rw [← (run_inside h).graph.fun_eq]
    apply graph_exists
    unfold word
    fd
  have nm (i) := (w i).1.1
  have mn (i) := (w i).2.2.1
  obtain ⟨x, hx⟩ := concatenate hn hm hu nm mn r
  have common (i) : Common (run H i) x := by
    intro t h₁ h₂
    rw [hx i t h₁ (trans h₂ (mn i)), ite_eq_left h₂]
  have val (i) : bit x (mid (run H i)) = bit r i := by
    rw [hx i _ (nm i) (mn i), ite_eq_right (ir _)]
  refine ⟨x, fun i => ⟨⟨common i, ?_, common (S i)⟩, val i⟩⟩
  intro t h₁ h₂
  rw [hx i t (ll (nm i) h₁) h₂, ite_eq_right (nlt h₁), val]

def starts (H : Real M → Real M) (i : N M) := cutAt (run H (S i))

theorem starts_in (h : Acts H) : Inside (starts H) := by
  unfold starts cutAt
  rw [← (run_inside h).graph.fun_eq]
  apply graph_exists
  fd

end Blocks

open Blocks

/-- The common word and the binary choice occupy successive subintervals
of each input block. The output blocks begin at the first actual splits. -/
theorem blocks (h : Acts H) (hc : Cont H) (he : Reduces H) (hu : TailRefine H)
    {A : M.obj} (hA : ∀ x, M.mem (H x).v A) : TraceP.ContainsTree (M := M) A := by
  have w := run_steps h hc he hu
  have low (i) : bound (run H i) ≤ starts H i := (w i).2.2.2.1
  have high (i) : starts H i < bound (run H (S i)) := (w i).2.2.2.2.1
  have lock (i) := (w i).2.2.2.2.2
  obtain ⟨u, hu⟩ := select h w (constant 0)
  obtain ⟨v, hv⟩ := select h w (constant 1)
  have stem {r x : Real M} (hx : Follows H r x) (j) (hj : j < starts H 0) :
      bit (H x) j = bit (H u) j := by
    apply (lock 0 x u (hx 0).1 (hu 0).1).1 j _ hj
    rw [run_zero h]
    simp only [bound, start, pack, hi_cp, lo_cp]
    exact zle _
  refine ⟨starts H, H u, H v, starts_in h, fun i => tll (high i) (low (S i)),
    fun j hj => (stem hv j hj).symm, ?_, ?_⟩
  · intro i eq
    have e := (lock i u v (hu i).1 (hv i).1).2.1.mp eq
    rw [(hu i).2, (hv i).2, constant_bit, constant_bit, b0, b1] at e
    exact nz e.symm
  · intro r
    obtain ⟨x, hx⟩ := select h w r
    refine ⟨H x, hA x, stem hx, ?_⟩
    intro i j hj hj'
    have same {a y : Real M} (hy : Follows H a y) (e : bit r i = bit a i) :
        bit (H x) j = bit (H y) j := by
      rcases split_lt j (bound (run H (S i))) with lt|le
      · apply (lock i x y (hx i).1 (hy i).1).2.2 _ j (ll (low i) hj) lt
        exact (hx i).2.trans (e.trans (hy i).2.symm)
      · exact (lock (S i) x y (hx (S i)).1 (hy (S i)).1).1 j le hj'
    split
    next e => exact same hu (by rw [constant_bit, b0, e])
    next e => exact same hv (by rw [constant_bit, b1]; exact (TraceP.bit_cases r i).resolve_left e)

end
end InvariantsUniversality.Chapter6.InternalJ
