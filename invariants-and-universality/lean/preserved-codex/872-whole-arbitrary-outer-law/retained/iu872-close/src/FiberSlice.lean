import FiberTable

/-!
A single map from the input degree array to one degree witnesses the
remaining row obstruction. Its only incidence data are the coordinates
computed by that degree almost surely. There is no outer law, output
array, or simultaneous choice of maps in the obstruction.
-/
namespace IU872.ZF
universe u
variable {V : Type u}

namespace Ops.Model
variable {M : Ops V} {h : M.Model} {I J D q a f s j L K C S G : V}

namespace ArrayData
variable (A : h.ArrayData D q I a)

/-- Conditional constancy for one degree-valued function graph. -/
def RowConst (G C : V) :=
  ∀ H, M.Diff I C H → M.AE C (h.space C h.tape) fun x =>
    ∃ v, M.E v D ∧ M.AE H (h.space H h.tape) fun y =>
      ∀ w : M.El (h.space I h.tape), M.Sub x.val w.val → M.Sub y.val w.val →
        M.App G (A.draws.eval w).val v

/-- One internal function and the set of inputs computed by its value.
The set is infinite or the other rows fail conditional constancy. -/
def RowFailure (L : V) :=
  ∃ G C, M.IsFun G (h.space I D) D ∧ M.Sub C I ∧
    A.Prob (fun x => ∀ i : M.El I, M.E i.val C ↔
      ∃ u v, M.App x.val i.val u ∧ M.App G x.val v ∧ M.App L u v) ∧
    (¬ M.Finite C ∨ ¬ A.RowConst G C)

end ArrayData

/-- Fix an outer parameter and one output index by first-order separation. -/
theorem fiber_slice_graph (h : M.Model)
    (ff : M.IsFun f (h.prod S (h.space I D)) (h.space J D))
    (hs : M.E s S) (hj : M.E j J) :
    ∃ G, M.IsFun G (h.space I D) D ∧ ∀ x v, M.E x (h.space I D) →
      (M.App G x v ↔ M.Output f s x j v) := by
  let P := fun x v => M.Output f s x j v
  have tot (x) (hx : M.E x (h.space I D)) :
      ∃ v, M.E v D ∧ P x v ∧ ∀ w, M.E w D → P x w → w = v := by
    obtain ⟨y,hy,fy,uy⟩ := ff.2 _ (h.op_mem.mpr ⟨hs,hx⟩)
    obtain ⟨v,hv,yv,uv⟩ := (h.space_iff.mp hy).2 _ hj
    refine ⟨v,hv,⟨y,fy,yv⟩,?_⟩
    rintro w _ ⟨z,fz,zw⟩
    exact uv _ (uy _ fz ▸ zw)
  obtain ⟨g,fg,eg⟩ := h.function _ _ P (by unfold P Output; zf_form) tot
  refine ⟨g,fg,?_⟩
  intro x v hx
  refine ⟨fun gv => ((eg _ _).mp gv).2.2,?_⟩
  rintro ⟨y,fy,yv⟩
  have hv := (h.app_mem (h.space_iff.mp (h.app_mem ff fy).2) yv).2
  exact (eg _ _).mpr ⟨hx,hv,y,fy,yv⟩

namespace ArrayData
variable (A : h.ArrayData D q I a)

/-- The incidence test for the sliced graph is precisely the j-th column
of the original computation table. -/
theorem fiber_slice_incidence (col : M.Column I K j C)
    (eg : ∀ x v, M.E x (h.space I D) → (M.App G x v ↔ M.Output f s x j v))
    (inc : A.Prob fun x => ∀ i : M.El I, M.App K i.val j ↔
      M.ComputesAt L f (M.op s x.val) i.val j) :
    A.Prob fun x => ∀ i : M.El I, M.E i.val C ↔
      ∃ u v, M.App x.val i.val u ∧ M.App G x.val v ∧ M.App L u v := by
  intro k hk
  obtain ⟨O,co,hit⟩ := inc k hk
  refine ⟨O,co,fun z => (hit z).imp_left ?_⟩
  intro tab i
  let x := A.draws.eval z
  refine ((col _).trans (and_iff_right i.property)).trans ((tab i).trans ?_)
  constructor
  · rintro ⟨x',s',y,u,v,e,fy,xu,yv,uv⟩
    obtain ⟨es,ex⟩ := h.op_inj.mp e
    subst s' x'
    exact ⟨u,v,xu,(eg _ _ x.property).mpr ⟨y,fy,yv⟩,uv⟩
  · rintro ⟨u,v,xu,gv,uv⟩
    obtain ⟨y,fy,yv⟩ := (eg _ _ x.property).mp gv
    exact ⟨x.val,s,y,u,v,rfl,fy,xu,yv,uv⟩

theorem fiber_slice_const_iff
    (eg : ∀ x v, M.E x (h.space I D) → (M.App G x v ↔ M.Output f s x j v)) :
    A.RowConst G C ↔ A.FiberConst f s j C := by
  have eq (w : M.El (h.space I h.tape)) (v) :
      M.App G (A.draws.eval w).val v = M.Output f s (A.draws.eval w).val j v :=
    propext (eg _ _ (A.draws.eval w).property)
  let test := fun (p : M.El (h.space I h.tape) → V → Prop) =>
    ∀ H, M.Diff I C H → M.AE C (h.space C h.tape) fun x =>
      ∃ v, M.E v D ∧ M.AE H (h.space H h.tape) fun y =>
        ∀ w : M.El (h.space I h.tape), M.Sub x.val w.val → M.Sub y.val w.val → p w v
  exact iff_of_eq (congrArg test (funext fun w => funext (eq w)))

/-- Applies to every parameter whose single column of the incidence
table holds, regardless of how large the set of such parameters is. -/
theorem fiber_slice_good (good : ¬ A.RowFailure L)
    (ff : M.IsFun f (h.prod S (h.space I D)) (h.space J D))
    (hs : M.E s S) (hj : M.E j J) (col : M.Column I K j C)
    (inc : A.Prob fun x => ∀ i : M.El I, M.App K i.val j ↔
      M.ComputesAt L f (M.op s x.val) i.val j) :
    M.Finite C ∧ A.FiberConst f s j C := by
  obtain ⟨G,fg,eg⟩ := h.fiber_slice_graph ff hs hj
  have table := A.fiber_slice_incidence col eg inc
  have sub : M.Sub C I := fun i e => ((col i).mp e).1
  have finite : M.Finite C :=
    Classical.byContradiction fun no => good ⟨G,C,fg,sub,table,.inl no⟩
  have constant : A.RowConst G C :=
    Classical.byContradiction fun no => good ⟨G,C,fg,sub,table,.inr no⟩
  exact ⟨finite,(A.fiber_slice_const_iff eg).mp constant⟩

end ArrayData
end Ops.Model

namespace ZFAD
variable {R : V → V → Prop} (z : ZFAD R) {I J D q a b L S U T : V}

/-- A simultaneous failure implies a failure for one unary graph and
one set of coordinates. Recorded incidence supplies finiteness and the
outer large event. Pattern supplies incidence at every other parameter
where the factor is required. -/
theorem fiber_slice_failure (d : z.model.Degrees D q L)
    (A : z.model.ArrayData D q I a) (B : z.model.ArrayData D q J b)
    (u : z.ops.Ultra S U) (dec : A.ZeroOne) (bad : A.SliceFailure B S U L T) :
    A.RowFailure L := by
  obtain ⟨f,K,ff,_,_,recK,cause⟩ := bad
  apply Classical.byContradiction
  intro good
  have pair := z.fiber_table_iff d A u dec ff recK
  suffices both : (∀ j, R j J → ∃ C, z.ops.Column I K j C ∧ z.ops.Finite C ∧
      A.Factors S L K f j C) ∧
      z.ops.Mass S U (fun s => ∀ j : z.ops.El J, A.Pattern L K f s.val j.val) from
    cause.elim (fun no => no both.1) (fun no => no both.2)
  apply pair.mpr
  obtain ⟨X,hx,rx⟩ := recK
  have onX (s : z.ops.El S) (sx : R s.val X) (j : z.ops.El J) (C)
      (col : z.ops.Column I K j.val C) :
      z.ops.Finite C ∧ A.FiberConst f s.val j.val C := by
    refine A.fiber_slice_good good ff s.property j.property col ?_
    intro k hk
    obtain ⟨O,co,hit⟩ := (rx.2 s).mp sx k hk
    exact ⟨O,co,fun y => (hit y).imp_left fun all i => all i j⟩
  refine ⟨?_,?_,?_⟩
  · intro j hj
    obtain ⟨C,col⟩ := z.model.sep I (fun i => z.ops.App K i j) (by zf_form)
    obtain ⟨s,sx⟩ := u.proper X hx
    exact ⟨C,col,(onX ⟨s,rx.1 s sx⟩ sx ⟨j,hj⟩ C col).1⟩
  · obtain ⟨Y,ry⟩ := z.fibers_internal d A dec ff K
    refine ⟨Y,u.mono X Y ry.1 ?_ hx,ry⟩
    intro s sx
    let x : z.ops.El S := ⟨s,rx.1 s sx⟩
    exact (ry.2 x).mpr fun j C col => (onX x sx j C col).2
  · intro s j C hs hj col pat
    exact (A.fiber_slice_good good ff hs hj col pat.1).2

end ZFAD
end IU872.ZF

