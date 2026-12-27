import MatchReverse
import DyadicAE

/-!
The matching equivalence and its every-map clause when either index
set is empty. With empty input the old block is the whole target, so
the reverse map can ignore the degree tuple in the ordered product.
-/

namespace IU872.ZF
universe u
variable {V : Type u}

namespace Ops.Model
variable {M : Ops V} {h : M.Model} {D q I a J b S U L T f : V}
set_option maxHeartbeats 2000000

namespace ArrayData
variable (A : h.ArrayData D q I a) (B : h.ArrayData D q J b)

theorem empty_decide (empty : ∀ i, ¬ M.E i I) : A.ZeroOne := by
  intro X sub
  by_cases inh : ∃ x, M.E x X
  · obtain ⟨x,hx⟩ := inh
    left
    apply law_mono A.full sub _ A.proper.1
    intro y hy
    have eq := h.fun_ext (h.space_iff.mp (sub _ hx)) (h.space_iff.mp hy)
      (fun i hi => (empty i hi).elim)
    exact eq ▸ hx
  · exact .inr ⟨_,A.proper.1,fun d =>
      ⟨fun e => ⟨e,fun dx => inh ⟨d,dx⟩⟩,And.left⟩⟩

private theorem prob_every {p : M.El (h.space I D) → Prop} (all : ∀ d, p d) :
    A.Prob p := fun k _ => ⟨M.zero,h.empty_cover I k,fun z => .inl (all (A.draws.eval z))⟩

private theorem empty_pattern (empty : ∀ i, ¬ M.E i I)
    (ff : M.IsFun f (h.prod S (h.space I D)) (h.space J D))
    (s : M.El S) (j : M.El J) (L : V) : A.Pattern L M.zero f s.val j.val := by
  refine ⟨A.prob_every (fun _ i => (empty _ i.property).elim),
    fun i hi => (empty i hi).elim,?_⟩
  intro _
  have fx : M.IsFun M.zero I D :=
    ⟨fun _ e => (h.empty e).elim,fun i e => (empty i e).elim⟩
  obtain ⟨y,hy,fy,_⟩ := ff.2 _ (h.op_mem.mpr ⟨s.property,h.space_iff.mpr fx⟩)
  obtain ⟨v,hv,yv,_⟩ := (h.space_iff.mp hy).2 _ j.property
  refine ⟨v,hv,A.prob_every ?_⟩
  intro d
  have eq := h.fun_ext (h.space_iff.mp d.property) fx (fun i hi => (empty i hi).elim)
  exact ⟨y,eq.symm ▸ fy,yv⟩

/-- On the empty domain retain the whole input. The factor is evaluation
of the original output graph at the specified coordinate. -/
private theorem empty_factor (empty : ∀ i, ¬ M.E i I)
    (ff : M.IsFun f (h.prod S (h.space I D)) (h.space J D)) (L : V)
    (j : V) (hj : M.E j J) :
    ∃ C, M.Column I M.zero j C ∧ M.Finite C ∧ A.Factors S L M.zero f j C := by
  have col : M.Column I M.zero j I :=
    fun i => ⟨fun hi => (empty i hi).elim,And.left⟩
  have fin : M.Finite I := ⟨M.zero,M.zero,h.ind.1,
    ⟨fun _ e => (h.empty e).elim,fun i e => (empty i e).elim⟩,fun _ _ _ e => (h.empty e).elim⟩
  let P := fun x v => ∃ y, M.App f x y ∧ M.App y j v
  have tot (x) (hx : M.E x (h.prod S (h.space I D))) :
      ∃ v, M.E v D ∧ P x v ∧ ∀ w, M.E w D → P x w → w = v := by
    obtain ⟨y,hy,fy,uy⟩ := ff.2 _ hx
    obtain ⟨v,hv,yv,uv⟩ := (h.space_iff.mp hy).2 _ hj
    refine ⟨v,hv,⟨y,fy,yv⟩,?_⟩
    rintro w _ ⟨t,ft,tw⟩
    exact uv _ (uy _ ft ▸ tw)
  obtain ⟨G,fg,eg⟩ := h.function _ _ P (by unfold P; zf_form) tot
  refine ⟨I,col,fin,G,fg,?_⟩
  intro s hs _
  apply A.prob_every
  intro d
  have fd := h.space_iff.mp d.property
  obtain ⟨v,_,gv,_⟩ := fg.2 _ (h.op_mem.mpr ⟨hs,d.property⟩)
  exact ⟨d.val,v,fd,fun _ _ => ⟨fun e => ⟨(h.app_mem fd e).1,e⟩,And.right⟩,
    gv,((eg _ _).mp gv).2.2⟩

/-- Lifting an outer graph along the first projection preserves its push
against the ordered tensor, using the inner unit and properness. -/
private theorem lift_outer_rk (t : h.Tensor S (h.space I D) U A.law T)
    (rk : M.RK S (h.space J D) U B.law) :
    M.RK (h.prod S (h.space I D)) (h.space J D) T B.law := by
  obtain ⟨r,fr,pr⟩ := rk
  let P := fun x v => ∃ s d, x = M.op s d ∧ M.App r s v
  have tot (x) (hx : M.E x (h.prod S (h.space I D))) :
      ∃ v, M.E v (h.space J D) ∧ P x v ∧ ∀ w, M.E w (h.space J D) → P x w → w = v := by
    obtain ⟨s,d,hs,_,rfl⟩ := h.prod_iff.mp hx
    obtain ⟨v,hv,rv,uv⟩ := fr.2 _ hs
    refine ⟨v,hv,⟨s,d,rfl,rv⟩,?_⟩
    rintro w _ ⟨s',d',e,rw⟩
    obtain ⟨rfl,rfl⟩ := h.op_inj.mp e
    exact uv _ rw
  obtain ⟨g,fg,eg⟩ := h.function _ _ P (by unfold P; zf_form) tot
  refine (h.tensor_rk_iff t (h.law_typed B.full)).mpr ⟨fg.eval,⟨g,fg.rep⟩,?_⟩
  intro p cp
  have eq (s : M.El S) (d : M.El (h.space I D)) :
      fg.eval (h.pack s d) = fr.eval s := by
    apply ((fg.rep.iff_app (h.pack s d) (fr.eval s)).mp _).symm
    exact (eg _ _).mpr ⟨(h.pack s d).property,(fr.eval s).property,
      s.val,d.val,rfl,fr.rep.2 s⟩
  have inner (s : M.El S) :
      M.Mass (h.space I D) A.law (fun d => p (fg.eval (h.pack s d))) ↔ p (fr.eval s) := by
    constructor
    · rintro ⟨Y,hy,rep⟩
      obtain ⟨x,hx⟩ := h.law_proper A.full hy
      let d : M.El (h.space I D) := ⟨x,rep.1 _ hx⟩
      exact (congrArg p (eq s d)).mp ((rep.2 d).mp hx)
    · intro a
      exact ⟨_,A.proper.1,fun _ e => e,fun d =>
        ⟨fun _ => (congrArg p (eq s d)).mpr a,fun _ => d.property⟩⟩
  exact (Iff.of_eq (congrArg (M.Mass S U) (funext fun s => propext (inner s)))).trans
    ((h.push_iff (h.law_typed B.full) fr.rep).mp pr p cp)

private theorem reverse_empty_input (empty : ∀ i, ¬ M.E i I)
    (t : h.Tensor S (h.space I D) U A.law T) :
    h.ObjectRight S U D q I a J b →
      M.RK (h.prod S (h.space I D)) (h.space J D) T B.law := by
  rintro ⟨E,K,e,c,W,sub,diff,ie,_,hc,res,sw,rk⟩
  have eq : E = J := by
    apply h.ext
    intro j
    refine ⟨sub j,?_⟩
    intro hj
    apply Classical.byContradiction
    intro nj
    obtain ⟨i,hi,_⟩ := ie.1.2 _ ((diff j).mpr ⟨hj,nj⟩)
    exact empty i hi
  subst E
  have ec : c = b := h.fun_ext hc B.param (fun j _ v cv => ((res j v).mp cv).2)
  subst c
  have ew := h.sample_unique sw B.sample
  subst W
  exact A.lift_outer_rk B t rk

end ArrayData
end Ops.Model

namespace ZFAD
variable {R : V → V → Prop} (z : ZFAD R) {D q L I a J b S U T : V}

/-- With either list empty there are no support edges. The full target
is the empty-support block and its image is obtained jointly. -/
private theorem supports_empty_side (d : z.model.Degrees D q L)
    (A : z.model.ArrayData D q I a) (B : z.model.ArrayData D q J b)
    (u : z.ops.Ultra S U) (t : z.model.Tensor S (z.model.space I D) U A.law T)
    (empty : (∀ i, ¬ R i I) ∨ (∀ j, ¬ R j J)) : A.AllSupports B S U L T := by
  intro f ff pf
  have pattern : z.ops.Mass S U (fun s =>
      ∀ j : z.ops.El J, A.Pattern L z.ops.zero f s.val j.val) := by
    refine ⟨S,u.unit,fun _ e => e,fun s => ⟨?_,fun _ => s.property⟩⟩
    intro _ j
    rcases empty with ei | ej
    · exact A.empty_pattern ei ff s j L
    · exact (ej _ j.property).elim
  have block : z.ops.EmptyBlock J z.ops.zero J := by
    intro j
    exact ⟨fun hj => ⟨hj,fun ⟨_,a⟩ => z.model.empty a⟩,And.left⟩
  obtain ⟨c,W,res,hc,sample,rk⟩ := z.match_empty_image A B d u t ff pf block pattern
  refine ⟨z.ops.zero,fun _ e => (z.model.empty e).elim,
    fun _ _ _ e => (z.model.empty e).elim,?_,pattern,?_,
    fun _ _ _ _ e => (z.model.empty e).elim,J,c,W,block,res,hc,sample,rk⟩
  · intro j hj
    rcases empty with ei | ej
    · exact A.empty_factor ei ff L j hj
    · exact (ej j hj).elim
  · refine ⟨S,u.unit,fun _ e => e,fun s => ⟨fun _ => A.prob_every ?_,fun _ => s.property⟩⟩
    intro _ i j
    rcases empty with ei | ej
    · exact (ei _ i.property).elim
    · exact (ej _ j.property).elim

theorem match_empty_target (d : z.model.Degrees D q L)
    (A : z.model.ArrayData D q I a) (B : z.model.ArrayData D q J b)
    (u : z.ops.Ultra S U) (t : z.model.Tensor S (z.model.space I D) U A.law T)
    (emptyJ : ∀ j, ¬ R j J) :
    z.ops.Ultra (z.model.space J D) B.law ∧ A.ObjectStatement B S U L T := by
  have dec := B.empty_decide emptyJ
  exact ⟨B.ultra_iff.mpr ⟨B.meet,dec⟩, (A.remaining_iff B).mpr
    ⟨z.supports_empty_side d A B u t (.inr emptyJ), z.match_reverse d A B u t dec⟩⟩

theorem match_empty_input (d : z.model.Degrees D q L)
    (A : z.model.ArrayData D q I a) (B : z.model.ArrayData D q J b)
    (u : z.ops.Ultra S U) (t : z.model.Tensor S (z.model.space I D) U A.law T)
    (emptyI : ∀ i, ¬ R i I) :
    z.ops.Ultra (z.model.space I D) A.law ∧ A.ObjectStatement B S U L T := by
  exact ⟨A.ultra_iff.mpr ⟨A.meet,A.empty_decide emptyI⟩, (A.remaining_iff B).mpr
    ⟨z.supports_empty_side d A B u t (.inl emptyI), A.reverse_empty_input B emptyI t⟩⟩

end ZFAD
end IU872.ZF
