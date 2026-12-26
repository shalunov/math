import IU632DavisGame

/-! A winning strategy for I embeds the selector reals into the payoff. -/
open IU823FO IU823FO.TraceP
noncomputable section
namespace InvariantsUniversality.Chapter6.InternalJ.Davis
universe u
variable {M : Model.{u}} {s : Fn M}
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

def record (s : Fn M) (x : Real M) :=
  iter 0 (fun i h => cp h (cp (s (cp i h)) (bit x i)))
def propose (s : Fn M) (x : Real M) (i : N M) := s (cp i (record s x i))

theorem record_step (hs : Inside s) (x : Real M) :
    Step (fun i h => cp h (cp (s (cp i h)) (bit x i))) :=
  fun i h => h.cp (((FnV.fixed hs).call (i.cp h)).cp ((FnV.fixed (bitIn x)).call i))

theorem num_record {Γ : Type u} {A : Ctx M Γ} {x : Γ → Real M} {i : Γ → N M}
    (hs : Inside s) (hx : RV A x) (hi : Num A i) :
    Num A (fun t => record s (x t) (i t)) := by
  apply Num.iter (s:=fun t j h => cp h (cp (s (cp j h)) (bit (x t) j))) (Num.const _) hi
  have j := Num.norm (V.last A).up
  have h := Num.norm (V.last A.up)
  exact h.cp (((FnV.fixed hs).call (j.cp h)).cp (hx.up.up.bit.call j))

theorem fn_propose {Γ : Type u} {A : Ctx M Γ} {x : Γ → Real M}
    (hs : Inside s) (hx : RV A x) : FnV A (fun t => propose s (x t)) := by
  have i := Num.norm (V.last A)
  exact (FnV.fixed hs).call (i.cp (num_record hs hx.up i))

theorem inside_propose (hs : Inside s) (x : Real M) : Inside (propose s x) :=
  (fn_propose (A:=base M) hs (.const x)).internal M.empty

theorem follows (hs : Inside s) (x : Real M) (i : N M) :
    propose s x i = s (cp i (history (propose s x) (bit x) i)) := by
  have d : Inside (record s x) :=
    graph_exists (num_record hs (.const x) (Num.norm (V.root M)))
  have e := hist_calc (inside_propose hs x) (bitIn x) d (iter_zero _ (record_step hs x))
    (iter_succ _ (record_step hs x)) i
  rw [e]
  rfl

/-- Equal outputs reveal the same selected bit at each common split.
The induction compares histories and accumulated words simultaneously. -/
theorem recover (hs : Inside s) {x y : Real M}
    (e : result (propose s x) (bit x) = result (propose s y) (bit y)) : x = y := by
  let p := propose s x
  let q := propose s y
  have hp := inside_propose hs x
  have hq := inside_propose hs y
  have hx := bitIn x
  have hy := bitIn y
  let agree := fun i => history p (bit x) i = history q (bit y) i ∧
    path p (bit x) i = path q (bit y) i
  have data (i) (h : agree i) : p i = q i ∧ bit x i = bit y i := by
    have a : p i = q i := (follows hs x i).trans
      ((congrArg (fun u => s (cp i u)) h.1).trans (follows hs y i).symm)
    have b := selection hp hx i
    change bit (result p (bit x)) (atBit (path p (bit x) i) (p i)) = _ at b
    rw [e, h.2, a, selection hq hy, bit_bool, bit_bool] at b
    exact ⟨a, b.symm⟩
  have all (n) : agree n := by
    apply D.ind (r:=agree) _ _ _ n
    · unfold agree p q
      rw [← hp.graph.fun_eq, ← hq.graph.fun_eq, ← hx.graph.fun_eq, ← hy.graph.fun_eq]
      repeat' first | with_reducible apply num_path | fo7
    · exact ⟨(hist_zero hp hx).trans (hist_zero hq hy).symm,
        (path_zero hp hx).trans (path_zero hq hy).symm⟩
    intro i h
    obtain ⟨a, b⟩ := data i h
    change propose s x i = propose s y i at a
    unfold agree
    rw [hist_s hp hx, hist_s hq hy, path_s hp hx, path_s hq hy, h.1, h.2, a, b]
    exact ⟨rfl, rfl⟩
  exact Real.by_bit fun i => (data i (all i)).2

theorem first_wins {U : M.obj} (hs : Inside s)
    (win : ∀ p q : Fn M, Inside p → Inside q →
      (∀ i, p i = s (cp i (history p q i))) → M.mem (result p q).v U) :
    Embeds M (cantor M) U := by
  let f := fun z => result (propose s (view M z)) (bit (view M z))
  have r := RV.view (V.root M)
  have vf := rv_result (fn_propose hs r) r.bit
  obtain ⟨g, hg, h⟩ := graph_exists_on (cantor M) (B:=fun z => M.mem z U) vf.v
    (fun z _ => win _ _ (inside_propose hs _) (bitIn _) (follows hs _))
  refine ⟨g, hg, fun x y hx hy e => ?_⟩
  let a : Real M := ⟨x, (M.power_spec _ _).mp hx⟩
  let b : Real M := ⟨y, (M.power_spec _ _).mp hy⟩
  rw [read_spec hg (h x hx), read_spec hg (h y hy)] at e
  change (f a.v).v = (f b.v).v at e
  unfold f at e
  rw [view_eq, view_eq] at e
  exact congrArg Real.v (recover hs (Real.ext e))

end InvariantsUniversality.Chapter6.InternalJ.Davis
