import DyadicAE
import Statement872

/-!
The entire constant block is the image of the outer law under a single
internal function graph. The inner law need only be a proper filter with
the simultaneous coded almost-everywhere principle.
-/
namespace IU872.ZF
universe u

namespace Ops.Model
variable {V : Type u} {M : Ops V} {h : M.Model}
variable {D q I a J S U f E C s j v w : V}
set_option maxHeartbeats 3000000

namespace ArrayData
variable (A : h.ArrayData D q I a)

/-- The fiber is a member of the original law, expressed using set parameters. -/
private def BlockValue (f s j v : V) :=
  ∃ X, M.E X A.law ∧ ∀ d, M.E d X ↔ M.E d (h.space I D) ∧ M.Output f s d j v

private theorem block_value_iff :
    A.BlockValue f s j v ↔ A.Prob (fun d => M.Output f s d.val j v) := by
  have test : M.Internal (h.space I D) (fun d => M.Output f s d.val j v) :=
    h.intro_test _ (fun d => M.Output f s d j v) (by unfold Output; zf_form) (fun _ => Iff.rfl)
  exact (mass_test (p := fun d => M.Output f s d j v) (fun _ => Iff.rfl)).symm.trans
    (A.exact_mass test).symm

private theorem block_value_unique
    (ff : M.IsFun f (h.prod S (h.space I D)) (h.space J D))
    (av : A.BlockValue f s j v) (aw : A.BlockValue f s j w) : v = w := by
  obtain ⟨X,hX,ex⟩ := av
  obtain ⟨Y,hY,ey⟩ := aw
  obtain ⟨Z,hZ,ez⟩ := A.meet X Y hX hY
  obtain ⟨d,hd⟩ := h.law_proper A.full hZ
  obtain ⟨dx,dy⟩ := (ez d).mp hd
  obtain ⟨x,fx,xv⟩ := ((ex d).mp dx).2
  obtain ⟨y,fy,yw⟩ := ((ey d).mp dy).2
  obtain rfl := h.app_unique ff fx fy
  exact h.app_unique (h.space_iff.mp (h.app_mem ff fx).2) xv yw

/-- Separation forms a single graph on all of S. A value at one good
point supplies a default array off the large set C. -/
private theorem block_graph (u : M.Ultra S U)
    (ff : M.IsFun f (h.prod S (h.space I D)) (h.space J D))
    (hc : M.E C U)
    (good : ∀ s : M.El S, M.E s.val C → ∀ j : M.El E, ∃ v, M.E v D ∧
      A.Prob (fun d => M.Output f s.val d.val j.val v)) :
    ∃ g, M.IsFun g S (h.space E D) ∧
      ∀ s x, M.E s C → M.App g s x → ∀ j v, M.E j E → M.App x j v →
        A.Prob (fun d => M.Output f s d.val j v) := by
  let Q := fun s x => ∀ j v, M.E j E → M.App x j v → A.BlockValue f s j v
  have onC (s) (sc : M.E s C) :
      ∃ x, M.E x (h.space E D) ∧ Q s x ∧ ∀ y, M.E y (h.space E D) → Q s y → y = x := by
    have tot (j) (hj : M.E j E) : ∃ v, M.E v D ∧ A.BlockValue f s j v ∧
        ∀ w, M.E w D → A.BlockValue f s j w → w = v := by
      obtain ⟨v,hv,av⟩ := good ⟨s,u.typed _ hc _ sc⟩ sc ⟨j,hj⟩
      have e : A.BlockValue f s j v := A.block_value_iff.mpr av
      exact ⟨v,hv,e,fun _ _ a => A.block_value_unique ff a e⟩
    obtain ⟨x,fx,ex⟩ := h.function E D (A.BlockValue f s)
      (by unfold BlockValue Output; zf_form) tot
    refine ⟨x,h.space_iff.mpr fx,fun _ _ _ a => ((ex _ _).mp a).2.2,?_⟩
    intro y hy ey
    have fy := h.space_iff.mp hy
    exact h.fun_ext fy fx (fun j hj v a =>
      (ex _ _).mpr ⟨hj,(h.app_mem fy a).2,ey j v hj a⟩)
  obtain ⟨s₀,sc⟩ := u.proper _ hc
  obtain ⟨x₀,hx₀,_,_⟩ := onC _ sc
  let P := fun s x => (M.E s C ∧ Q s x) ∨ (¬ M.E s C) ∧ x = x₀
  have tot (s) (_ : M.E s S) : ∃ x, M.E x (h.space E D) ∧ P s x ∧
      ∀ y, M.E y (h.space E D) → P s y → y = x := by
    by_cases e : M.E s C
    · obtain ⟨x,hx,qx,ux⟩ := onC _ e
      exact ⟨x,hx,.inl ⟨e,qx⟩,fun y hy a =>
        ux y hy (a.resolve_right (fun b => b.1 e)).2⟩
    · exact ⟨x₀,hx₀,.inr ⟨e,rfl⟩,fun _ _ a => (a.resolve_left (fun b => e b.1)).2⟩
  obtain ⟨g,fg,eg⟩ := h.function S (h.space E D) P
    (by unfold P Q BlockValue Output; zf_form) tot
  refine ⟨g,fg,?_⟩
  intro s x e sx j v hj a
  have qx := (((eg _ _).mp sx).2.2.resolve_right (fun b => b.1 e)).2
  exact A.block_value_iff.mp (qx j v hj a)

end ArrayData

private theorem block_mass_congr (h : M.Model) (u : M.Ultra S U) (hc : M.E C U)
    {p r : M.El S → Prop} (cp : M.Internal S p) (cr : M.Internal S r)
    (eq : ∀ s, M.E s.val C → (p s ↔ r s)) :
    M.Mass S U p ↔ M.Mass S U r := by
  obtain ⟨X,rx⟩ := cp
  obtain ⟨Y,ry⟩ := cr
  rw [h.mass_rep rx,h.mass_rep ry]
  constructor
  · intro hx
    obtain ⟨Z,hz,ez⟩ := u.meet _ _ hc hx
    refine u.mono Z Y ry.1 ?_ hz
    intro s hs
    obtain ⟨sc,sx⟩ := (ez _).mp hs
    let t : M.El S := ⟨s,rx.1 _ sx⟩
    exact (ry.2 t).mpr ((eq t sc).mp ((rx.2 t).mp sx))
  · intro hy
    obtain ⟨Z,hz,ez⟩ := u.meet _ _ hc hy
    refine u.mono Z X rx.1 ?_ hz
    intro s hs
    obtain ⟨sc,sy⟩ := (ez _).mp hs
    let t : M.El S := ⟨s,ry.1 _ sy⟩
    exact (rx.2 t).mpr ((eq t sc).mpr ((ry.2 t).mp sy))

end Ops.Model

namespace ZFAD
variable {V : Type u} {R : V → V → Prop} (z : ZFAD R) {D q I a J b S U T f E r W : V}
set_option maxHeartbeats 3000000

/-- One incidence relation codes the tests for all coordinates. Outside
the block the indexed assertion is vacuous. -/
private theorem match_block_joint (A : z.model.ArrayData D q I a)
    (ff : z.ops.IsFun f (z.model.prod S (z.model.space I D)) (z.model.space J D))
    (sub : z.ops.Sub E z.ops.N)
    (fr : z.ops.IsFun r (z.model.space J D) (z.model.space E D))
    (er : ∀ y x, z.ops.App r y x → z.ops.Restriction y E x)
    (s : z.ops.El S) (x : z.ops.El (z.model.space E D))
    (each : ∀ j v, R j E → z.ops.App x.val j v →
      A.Prob (fun d => z.ops.Output f s.val d.val j v)) :
    A.Prob (fun d => fr.eval (ff.eval (z.model.pack s d)) = x) := by
  let X := z.model.space I z.model.tape
  let p := fun (y : z.ops.El X) (j : z.ops.El z.ops.N) =>
    R j.val E → ∀ v, z.ops.App x.val j.val v →
      z.ops.Output f s.val (A.draws.eval y).val j.val v
  have fam : z.ops.Family X z.ops.N p := by
    refine z.model.family_of_formula X z.ops.N
      (fun y j => z.ops.E j E → ∀ v d, z.ops.App x.val j v → z.ops.App A.draw y d →
        z.ops.Output f s.val d j v) (by unfold Ops.Output; zf_form) ?_
    intro y j
    refine ⟨fun a e v xv => a e _ _ xv (A.draws.rep.2 y),?_⟩
    intro a e v d xv yd
    rw [z.model.app_unique A.draws yd (A.draws.rep.2 y)]
    exact a e v xv
  have fx := z.model.space_iff.mp x.property
  have all : ∀ j, z.ops.AE I X (fun y => p y j) := by
    intro j k hk
    by_cases e : R j.val E
    · obtain ⟨v,_,xv,u⟩ := fx.2 _ e
      obtain ⟨O,co,ok⟩ := each _ _ e xv k hk
      refine ⟨O,co,fun y => (ok y).imp_left ?_⟩
      intro out _ w xw
      rw [u w xw]
      exact out
    · exact ⟨_,z.model.empty_cover I k,fun _ => .inl (fun a => (e a).elim)⟩
  intro k hk
  obtain ⟨O,co,ok⟩ := z.dyadic_ae_family A.subset fam all k hk
  refine ⟨O,co,fun y => (ok y).imp_left ?_⟩
  intro joint
  let d := z.model.pack s (A.draws.eval y)
  have res := er _ _ (fr.rep.2 (ff.eval d))
  apply Subtype.ext
  symm
  apply z.model.fun_ext fx (z.model.space_iff.mp (fr.eval (ff.eval d)).property)
  intro j hj v xv
  obtain ⟨out,fo,ov⟩ := joint ⟨j,sub _ hj⟩ hj v xv
  have e : out = (ff.eval d).val := z.model.app_unique ff fo (ff.rep.2 d)
  exact (res _ _).mpr ⟨hj,e ▸ ov⟩

/-- The projected law is an RK image of U. In particular the same graph
works for every internal test of the whole block, including correlated
tests not determined by a single coordinate. -/
theorem match_block_on (A : z.model.ArrayData D q I a) (B : z.model.ArrayData D q J b)
    (u : z.ops.Ultra S U)
    (t : z.model.Tensor S (z.model.space I D) U A.law T)
    (ff : z.ops.IsFun f (z.model.prod S (z.model.space I D)) (z.model.space J D))
    (pf : z.ops.Push (z.model.prod S (z.model.space I D)) (z.model.space J D) T f B.law)
    (sub : z.ops.Sub E J)
    (fr : z.ops.IsFun r (z.model.space J D) (z.model.space E D))
    (er : ∀ y x, z.ops.App r y x → z.ops.Restriction y E x)
    (pr : z.ops.Push (z.model.space J D) (z.model.space E D) B.law r W)
    {C : V} (hc : R C U)
    (each : ∀ s : z.ops.El S, R s.val C → ∀ j : z.ops.El E, ∃ v, R v D ∧
      A.Prob (fun d => z.ops.Output f s.val d.val j.val v)) :
    z.ops.RK S (z.model.space E D) U W := by
  obtain ⟨g,fg,good⟩ := A.block_graph u ff hc each
  have tw : z.ops.Sub W (z.ops.pow (z.model.space E D)) :=
    fun Y hy => z.model.pow.mpr (((pr Y).mp hy).1)
  refine ⟨g,fg,(z.model.push_iff tw fg.rep).mpr ?_⟩
  intro p cp
  have cg := z.model.map_pull (f := fg.eval) ⟨g,fg.rep⟩ cp
  have cr := z.model.map_pull (f := fr.eval) ⟨r,fr.rep⟩ cp
  have cf := z.model.map_pull (f := ff.eval) ⟨f,ff.rep⟩ cr
  have sections := z.model.sections A.law cf
  have first := (z.model.push_iff (z.model.law_typed B.full) ff.rep).mp pf _ cr
  have second := (z.model.push_iff tw fr.rep).mp pr _ cp
  refine (Ops.Model.block_mass_congr z.model u hc cg sections ?_).trans
    ((z.model.tensor_mass t cf).symm.trans (first.trans second))
  intro s sc
  have joint := z.match_block_joint A ff (fun j hj => B.subset _ (sub j hj))
    fr er s (fg.eval s) (good _ _ sc (fg.rep.2 s))
  refine Iff.trans ?_ (A.exact_mass (z.model.inner_section cf s))
  constructor
  · intro hit k hk
    obtain ⟨O,co,ok⟩ := joint k hk
    refine ⟨O,co,fun y => (ok y).imp_left ?_⟩
    intro e
    exact (congrArg p e).mpr hit
  · intro mass
    obtain ⟨O,co,ok⟩ := z.model.ae_meet A.subset joint mass _
      (z.model.ind.2 _ z.model.ind.1)
    apply Classical.byContradiction
    intro bad
    apply z.model.full_too_large I _ O _ co.2
    intro y hy
    exact (ok ⟨y,hy⟩).resolve_left (fun pair => bad ((congrArg p pair.1).mp pair.2))

theorem match_block (A : z.model.ArrayData D q I a) (B : z.model.ArrayData D q J b)
    (u : z.ops.Ultra S U)
    (t : z.model.Tensor S (z.model.space I D) U A.law T)
    (ff : z.ops.IsFun f (z.model.prod S (z.model.space I D)) (z.model.space J D))
    (pf : z.ops.Push (z.model.prod S (z.model.space I D)) (z.model.space J D) T f B.law)
    (sub : z.ops.Sub E J)
    (fr : z.ops.IsFun r (z.model.space J D) (z.model.space E D))
    (er : ∀ y x, z.ops.App r y x → z.ops.Restriction y E x)
    (pr : z.ops.Push (z.model.space J D) (z.model.space E D) B.law r W)
    (typ : z.ops.Mass S U (fun s => ∀ j : z.ops.El E, ∃ v, R v D ∧
      A.Prob (fun d => z.ops.Output f s.val d.val j.val v))) :
    z.ops.RK S (z.model.space E D) U W := by
  obtain ⟨C,hc,c⟩ := typ
  exact z.match_block_on A B u t ff pf sub fr er pr hc (fun s => (c.2 s).mp)

end ZFAD
end IU872.ZF
