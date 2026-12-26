import IU632Bound

/-! Coding reals at the cut points of a growing sequence of words. -/
open IU16410 IU823FO IU823FO.TraceP
noncomputable section
namespace InvariantsUniversality.Chapter6.InternalJ
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 800000
set_option maxRecDepth 3000

open Classical
theorem sparse_real {w : Fn M} (hw : Chain w) :
    ∃ X : Real M → Real M, Acts X ∧ Cont X ∧ Reduces X ∧
      ∀ (r : Real M) (n j : N M), lo (w n) < j → j < lo (w (S n)) →
        bit (X r) j = bool (look (w (S n)) j) := by
  let atPos := fun j => pick 0 (fun k => lo (w k) = j)
  let f := fun (r : Real M) (j : N M) =>
    if ∃ k, lo (w k) = j then bit r (atPos j) else lim w j
  let X := fun r => tape (f r)
  have d : FnV (base M) (fun z => f (view M z)) := by
    unfold FnV f atPos lim bit
    rw [← hw.internal.graph.fun_eq]
    repeat' first | with_reducible apply Num.pick | fo7
  have hf (r : Real M) : Inside (f r) := by
    have t := d.internal r.v
    rwa [view_eq] at t
  have strict {i j} (e : i < j) : lo (w i) < lo (w j) :=
    tll (hw.more i) (hw.mono (Sle.mpr e)).1
  have atCut (r) (n) : bit (X r) (lo (w n)) = bit r n := by
    have eq : atPos (lo (w n)) = n := by
      apply pick_spec (p:=fun k => lo (w k) = lo (w n)) rfl
      intro k ek
      exact anti ((total k n).resolve_right fun e => ne_of_lt (strict e) ek.symm)
        ((total n k).resolve_right fun e => ne_of_lt (strict e) ek)
    change bit (tape (f r)) _ = _
    rw [(hf r).bit_tape]
    simp only [f,ite_eq_left (show ∃ k, lo (w k) = lo (w n) from ⟨n,rfl⟩),eq,bit_bool]
  have other (r) (j) (e : ¬ ∃ k, lo (w k) = j) : bit (X r) j = bool (lim w j) := by
    change bit (tape (f r)) _ = _
    rw [(hf r).bit_tape]
    simp only [f,ite_eq_right e]

  refine ⟨X,acts_of_rv d.tape,?_,?_,?_⟩
  · intro x n
    refine ⟨n,fun y h j hj => ?_⟩
    by_cases e : ∃ k, lo (w k) = j
    · obtain ⟨k,rfl⟩ := e
      rw [atCut,atCut,h k (llt (hw.size k) hj)]
    · rw [other x j e,other y j e]
  · intro x y
    constructor
    · rintro ⟨n,h⟩
      refine ⟨n,fun i hi => ?_⟩
      have e := h _ (ll hi (hw.size i))
      rwa [atCut,atCut] at e
    · rintro ⟨n,h⟩
      refine ⟨lo (w n),fun j hj => ?_⟩
      by_cases e : ∃ k, lo (w k) = j
      · obtain ⟨k,rfl⟩ := e
        rw [atCut,atCut,h k ((total n k).resolve_right fun a => nlt hj (strict a))]
      · rw [other x j e,other y j e]
  · intro r n j a b
    have e : ¬ ∃ k, lo (w k) = j := by
      rintro ⟨k,rfl⟩
      rcases total (S n) k with t|t
      · exact nlt (hw.mono t).1 b
      · exact nlt (hw.mono (ltS.mp t)).1 a
    rw [other r j e,hw.readout b]

end InvariantsUniversality.Chapter6.InternalJ
