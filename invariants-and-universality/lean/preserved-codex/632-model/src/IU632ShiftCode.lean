import IU632ShiftMark

/-! Shifted equality of binary tails reduces to eventual equality of
internal number-valued codes. The two cases have disjoint tags. -/
open IU823FO IU823FO.TraceP
noncomputable section
namespace InvariantsUniversality.Chapter6.InternalJ
open Classical
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 800000
set_option maxRecDepth 3000

namespace Shift
variable {x y : Real M} {n k : N M}

/-- A common length and equal reads of the concatenation up to marker n. -/
private def Through (x y : Real M) (k n : N M) :=
  ∃ a, pos x n = plus (pos x k) a ∧ pos y n = plus (pos y k) a ∧
    ∀ i, i < a → bit x (plus (pos x k) i) = bit y (plus (pos y k) i)

private theorem through_base (x y : Real M) (k : N M) : Through x y k k :=
  ⟨0,(p0 _).symm,(p0 _).symm,fun i hi => (lt0 i hi).elim⟩

private theorem through_step (hx : Active x) (hy : Active y)
    (eq : block x n = block y n) (h : Through x y k n) : Through x y k (S n) := by
  obtain ⟨a,hu,hv,read⟩ := h
  have d : len x n = len y n := by simpa only [block,lo_tab] using congrArg lo eq
  refine ⟨plus a (len x n),?_,?_,?_⟩
  · rw [hx.advance n,hu,plusAssoc]
  · rw [hy.advance n,hv,plusAssoc,d]
  intro i hi
  rcases split_sum a (len x n) i hi with u|⟨j,hj,rfl⟩
  · exact read i u
  · have hj' : j < len y n := d ▸ hj
    rw [← plusAssoc,← plusAssoc,← hu,← hv,← read_block hj,← read_block hj',eq]

theorem blocks_tail (hx : Active x) (hy : Active y)
    (eq : ∀ n, k ≤ n → block x n = block y n) : Tail (bit x) (bit y) := by
  have through (n) (hn : k ≤ n) : Through x y k n := by
    apply D.ind (r:=fun j => k ≤ j → Through x y k j) _ _ _ n hn
    · unfold Through
      rw [← (pos_inside x).graph.fun_eq,← (pos_inside y).graph.fun_eq,
        ← (bitIn x).graph.fun_eq,← (bitIn y).graph.fun_eq]
      fd
    · intro e; rw [anti e (zle _)]; exact through_base _ _ _
    intro i ih hi
    rcases hi with e|e
    · rw [e]; exact through_base _ _ _
    · exact through_step hx hy (eq _ (ltS.mp e)) (ih (ltS.mp e))
  refine ⟨pos x k,pos y k,fun i => ?_⟩
  obtain ⟨m,hm⟩ := hx.escape (S (plus (pos x k) i))
  obtain ⟨a,hu,_,read⟩ := through (plus k m) (leP _ _)
  have t := Sle.mp (hm (plus k m) (leQ _ _))
  rw [hu] at t
  exact read i ((split_lt i a).resolve_right fun e => nlt (monoR _ e) t)

theorem inactive_tail (hx : ¬ Active x) (hy : ¬ Active y)
    (eq : ∀ n, k ≤ n → wordsOf x n = wordsOf y n) : Tail (bit x) (bit y) := by
  obtain ⟨i,hi⟩ := inactive_exact hx
  obtain ⟨j,hj⟩ := inactive_exact hy
  refine ⟨i,j,fun a => ?_⟩
  have high : a < plus k (S a) := tll (next _) (leQ _ _)
  rw [hi _ a high,hj _ a high,eq _ (leP _ _)]

end Shift

open Shift

/-- Record successive blocks, including empty ones. If the search is not
cofinal, record the canonical suffix by its nested prefix codes. -/
def shiftCode (x : Real M) : Fn M := fun n =>
  if Active x then cp 0 (block x n) else cp 1 (wordsOf x n)

theorem fn_shiftCode {Γ : Type u} {A : Ctx M Γ} {x : Γ → Real M} (h : RV A x) :
    FnV A (fun a => shiftCode (x a)) :=
  Num.cond (d_active h.up) ((Num.const _).cp (numBlock h.up (Num.norm (V.last _))))
    ((Num.const _).cp (fnWords h))

theorem shiftCode_iff (x y : Real M) :
    (∃ n, ∀ i, n ≤ i → shiftCode x i = shiftCode y i) ↔ Tail (bit x) (bit y) := by
  constructor
  · rintro ⟨n,he⟩
    have first := he n (refl _)
    by_cases hx : Active x
    · by_cases hy : Active y
      · apply blocks_tail (k:=n) hx hy
        intro i hi
        have e := he i hi
        rw [shiftCode,shiftCode,ite_eq_left hx,ite_eq_left hy] at e
        exact (cp_inj e).2
      · rw [shiftCode,shiftCode,ite_eq_left hx,ite_eq_right hy] at first
        exact (nz (cp_inj first).1.symm).elim
    · by_cases hy : Active y
      · rw [shiftCode,shiftCode,ite_eq_right hx,ite_eq_left hy] at first
        exact (nz (cp_inj first).1).elim
      · apply inactive_tail (k:=n) hx hy
        intro i hi
        have e := he i hi
        rw [shiftCode,shiftCode,ite_eq_right hx,ite_eq_right hy] at e
        exact (cp_inj e).2
  · rintro ⟨r,s,h⟩
    have g : Aligned x y r s := h
    by_cases hx : Active x
    · have hy := g.active hx
      obtain ⟨m,hm⟩ := hx.escape r
      obtain ⟨n,hn⟩ := hy.escape s
      refine ⟨plus m n,fun i hi => ?_⟩
      rw [shiftCode,shiftCode,ite_eq_left hx,ite_eq_left hy,
        g.block_eq hx hy (hm i (ll (leP _ _) hi)) (hn i (ll (leQ _ _) hi))]
    · have hy : ¬ Active y := fun u => hx (g.symm.active u)
      refine ⟨0,fun i _ => ?_⟩
      rw [shiftCode,shiftCode,ite_eq_right hx,ite_eq_right hy,g.words]

end InvariantsUniversality.Chapter6.InternalJ
