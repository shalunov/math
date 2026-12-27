import MatchResidual

/-!
A conditional form of the factor assertion. The hypotheses quantify over
the raw retained tapes and over the remaining random rows. To obtain the
factor on degrees, compare any two retained samples with the same drawn
degrees against one common completion. The resulting partial graph is
internal and receives a fixed default outside its domain.
-/
namespace IU872.ZF
universe u
variable {V : Type u}

namespace Ops.Model
variable {M : Ops V} {h : M.Model}
variable {I J D q a f s j K S L C H u v w x y : V}
set_option maxHeartbeats 3000000

theorem fiber_point (h : M.Model) {p : M.El (h.space C h.tape) → Prop}
    (ae : M.AE C (h.space C h.tape) p) : ∃ x, p x := by
  obtain ⟨O,co,hit⟩ := ae _ (h.ind.2 _ h.ind.1)
  apply Classical.byContradiction
  intro none
  apply h.full_too_large C _ O _ co.2
  intro z hz
  exact (hit ⟨z,hz⟩).resolve_left fun a => none ⟨_,a⟩

namespace ArrayData
variable (A : h.ArrayData D q I a)

/-- With x retained, almost every completion has the same output v. -/
def FiberAt (f s j H x v : V) :=
  M.AE H (h.space H h.tape) fun y =>
    ∀ w : M.El (h.space I h.tape), M.Sub x w.val → M.Sub y.val w.val →
      M.Output f s (A.draws.eval w).val j v

/-- Conditional constancy on almost every tuple of retained tapes.
The value may vary with that tuple and no function selecting it is supplied. -/
def FiberConst (f s j C : V) :=
  ∀ H, M.Diff I C H → M.AE C (h.space C h.tape) fun x =>
    ∃ v, M.E v D ∧ A.FiberAt f s j H x.val v

/-- When there is no retained coordinate the section is the whole draw. -/
theorem fiber_empty_iff (empty : ∀ i, ¬ M.E i C) :
    A.FiberConst f s j C ↔ ∃ v, M.E v D ∧ A.Prob (fun d => M.Output f s d.val j v) := by
  constructor
  · intro cond
    have diff : M.Diff I C I := fun i => ⟨fun e => ⟨e,empty i⟩,And.left⟩
    obtain ⟨x,v,hv,good⟩ := h.fiber_point (cond I diff)
    have fx := h.space_iff.mp x.property
    refine ⟨v,hv,?_⟩
    intro k hk
    obtain ⟨O,co,hit⟩ := good k hk
    refine ⟨O,co,fun y => (hit y).imp_left ?_⟩
    intro g
    refine g y ?_ (fun _ e => e)
    intro t ht
    obtain ⟨i,_,hi,_⟩ := fx.1 _ ht
    exact (empty i hi).elim
  · rintro ⟨v,hv,good⟩ H diff
    have eq : H = I := h.ext fun i => (diff i).trans ⟨And.left,fun e => ⟨e,empty i⟩⟩
    subst H
    intro k _
    refine ⟨_,h.empty_cover C k,fun x => .inl ⟨v,hv,?_⟩⟩
    intro l hl
    obtain ⟨O,co,hit⟩ := good l hl
    refine ⟨O,co,fun y => (hit y).imp_left ?_⟩
    intro a w _ yw
    have ew : y = w := Subtype.ext <| h.fun_ext (h.space_iff.mp y.property)
      (h.space_iff.mp w.property) fun _ _ _ e => yw _ e
    exact ew ▸ a

/-- Every extension of the retained sample x gives the same restriction u
of the degree tuple. -/
def FiberKey (C x u : V) := ∀ w d, M.App A.draw w d → M.Sub x w → M.Restriction d C u

private theorem fiber_row (cover : M.Cover q h.tape D) {i t z d d' : V}
    (hi : M.E i I) (ht : M.E t h.tape) (wd : M.App A.draw w d)
    (zd : M.App A.draw z d') (wt : M.App w i t) (zt : M.App z i t) :
    ∀ v, M.App d i v ↔ M.App d' i v := by
  obtain ⟨_,fd,rd⟩ := (A.draw_iff _ _).mp wd
  obtain ⟨_,fd',rd'⟩ := (A.draw_iff _ _).mp zd
  obtain ⟨b,hb,ab,_⟩ := A.param.2 _ hi
  obtain ⟨_,_,_,un⟩ := h.draw_coordinate cover hb ht
  obtain ⟨c,_,dc,_⟩ := fd.2 _ hi
  obtain ⟨c',_,dc',_⟩ := fd'.2 _ hi
  obtain ⟨r,fr,qr⟩ := rd _ hi _ _ _ ab wt dc
  obtain ⟨r',fr',qr'⟩ := rd' _ hi _ _ _ ab zt dc'
  have eq := (un _ _ fr qr).trans (un _ _ fr' qr').symm
  subst c'
  intro v
  exact ⟨fun dv => h.app_unique fd dc dv ▸ dc',fun dv => h.app_unique fd' dc' dv ▸ dc⟩

theorem fiber_key (cover : M.Cover q h.tape D) (sub : M.Sub C I)
    (diff : M.Diff I C H) (fx : M.IsFun x C h.tape) :
    ∃ u, M.IsFun u C D ∧ A.FiberKey C x u := by
  have sh : M.Sub H I := fun _ e => ((diff _).mp e).1
  obtain ⟨y,fy,_⟩ := h.dyadic_restrict sh A.param
  obtain ⟨z,fz,xz,_⟩ := h.dyadic_patch sub diff fx fy
  obtain ⟨d,hd,zd,_⟩ := A.draws.2 _ (h.space_iff.mpr fz)
  obtain ⟨u,fu,res,_⟩ := h.restrict_list (h.space_iff.mp hd) sub
  refine ⟨u,fu,?_⟩
  intro w d' wd xw i v
  refine (res i v).trans ?_
  apply and_congr_right
  intro hi
  obtain ⟨t,ht,xt,_⟩ := fx.2 _ hi
  exact A.fiber_row cover (sub i hi) ht zd wd (xz _ xt) (xw _ xt) v

/-- Two samples with a common retained key and a common remaining array
have identical degree draws, even if their retained tapes differ. -/
theorem fiber_draw_eq (cover : M.Cover q h.tape D) (diff : M.Diff I C H)
    {x' z d d' : V} (key : A.FiberKey C x u) (key' : A.FiberKey C x' u)
    (fy : M.IsFun y H h.tape)
    (wd : M.App A.draw w d) (zd : M.App A.draw z d')
    (xw : M.Sub x w) (xz : M.Sub x' z) (yw : M.Sub y w) (yz : M.Sub y z) :
    d = d' := by
  apply h.fun_ext ((A.draw_iff _ _).mp wd).2.1 ((A.draw_iff _ _).mp zd).2.1
  intro i hi v dv
  by_cases ic : M.E i C
  · have uv := (key _ _ wd xw _ _).mpr ⟨ic,dv⟩
    exact ((key' _ _ zd xz _ _).mp uv).2
  · obtain ⟨t,ht,yt,_⟩ := fy.2 _ ((diff _).mpr ⟨hi,ic⟩)
    exact (A.fiber_row cover hi ht wd zd (yw _ yt) (yz _ yt) v).mp dv

private def Candidate (C H f s j u v : V) :=
  ∃ x, M.E x (h.space C h.tape) ∧ A.FiberKey C x u ∧ A.FiberAt f s j H x v

private theorem candidate_unique (cover : M.Cover q h.tape D) (sub : M.Sub C I)
    (diff : M.Diff I C H) (ff : M.IsFun f (h.prod S (h.space I D)) (h.space J D))
    {v' : V} (e : A.Candidate C H f s j u v) (e' : A.Candidate C H f s j u v') :
    v = v' := by
  obtain ⟨x,hx,key,full⟩ := e
  obtain ⟨x',hx',key',full'⟩ := e'
  have sh : M.Sub H M.N := fun i hi => A.subset i (((diff _).mp hi).1)
  obtain ⟨p,good,good'⟩ := h.fiber_point (h.ae_meet sh full full')
  have fp := h.space_iff.mp p.property
  obtain ⟨w,fw,xw,pw⟩ := h.dyadic_patch sub diff (h.space_iff.mp hx) fp
  obtain ⟨z,fz,xz,pz⟩ := h.dyadic_patch sub diff (h.space_iff.mp hx') fp
  let r : M.El (h.space I h.tape) := ⟨w,h.space_iff.mpr fw⟩
  let r' : M.El (h.space I h.tape) := ⟨z,h.space_iff.mpr fz⟩
  have eq := A.fiber_draw_eq cover diff key key' fp
    (A.draws.rep.2 r) (A.draws.rep.2 r') xw xz pw pz
  obtain ⟨b,fb,bv⟩ := good r xw pw
  obtain ⟨b',fb',bv'⟩ := good' r' xz pz
  rw [eq] at fb
  obtain rfl := h.app_unique ff fb fb'
  exact h.app_unique (h.space_iff.mp (h.app_mem ff fb').2) bv bv'

/-- Reify all the possible conditional values in one internal relation.
An internal table of cover costs keeps the first-order formula finite. -/
private theorem candidate_table (S C H f j : V) :
    ∃ r, ∀ s u v, M.App r (M.op s u) v ↔
      M.E s S ∧ M.E u (h.space C D) ∧ M.E v D ∧ A.Candidate C H f s j u v := by
  let X := h.space C h.tape
  let Y := h.space H h.tape
  obtain ⟨cost,_,ec⟩ := h.graph M.N (M.pow Y) (M.CostCover H Y) (M.cost_fo H Y)
  let P := fun t v => ∃ s u x, t = M.op s u ∧ M.E x X ∧ A.FiberKey C x u ∧
    ∀ k, M.E k M.N → ∃ O, M.App cost k O ∧ ∀ y, M.E y Y →
      (∀ w d, M.App A.draw w d → M.Sub x w → M.Sub y w → M.Output f s d j v) ∨ M.E y O
  have dec : M.FO (fun e : V × V => P e.1 e.2) := by
    unfold P FiberKey Restriction Sub Output
    zf_form
  obtain ⟨r,_,er⟩ := h.graph (h.prod S (h.space C D)) D P dec
  refine ⟨r,?_⟩
  intro s u v
  rw [er,h.op_mem]
  constructor
  · rintro ⟨⟨hs,hu⟩,hv,s',u',x,eq,hx,key,full⟩
    obtain ⟨es,eu⟩ := h.op_inj.mp eq
    subst s' u'
    refine ⟨hs,hu,hv,x,hx,key,?_⟩
    intro k hk
    obtain ⟨O,co,hit⟩ := full k hk
    refine ⟨O,((ec _ _).mp co).2.2,fun y => (hit _ y.property).imp_left ?_⟩
    exact fun good w => good _ _ (A.draws.rep.2 w)
  · rintro ⟨hs,hu,hv,x,hx,key,full⟩
    refine ⟨⟨hs,hu⟩,hv,s,u,x,rfl,hx,key,?_⟩
    intro k hk
    obtain ⟨O,co,hit⟩ := full k hk
    refine ⟨O,(ec _ _).mpr ⟨hk,h.pow.mpr co.1.1,co⟩,?_⟩
    intro y hy
    refine (hit ⟨y,hy⟩).imp_left ?_
    intro good w d wd xw yw
    let a' : M.El (h.space I h.tape) := ⟨w,(h.app_mem A.draws wd).1⟩
    have eq : d = (A.draws.eval a').val := h.app_unique A.draws wd (A.draws.rep.2 a')
    exact eq.symm ▸ good a' xw yw

/-- A single total graph on all parameters and retained degree tuples.
At an input admitting a conditional value the graph returns that value.
The default is the degree of the constant zero tape. -/
theorem fiber_graph (cover : M.Cover q h.tape D) (sub : M.Sub C I)
    (diff : M.Diff I C H) (ff : M.IsFun f (h.prod S (h.space I D)) (h.space J D))
    (j : V) :
    ∃ G, M.IsFun G (h.prod S (h.space C D)) D ∧
      ∀ s x u v, M.E s S → M.E x (h.space C h.tape) → M.IsFun u C D → M.E v D →
        A.FiberKey C x u → A.FiberAt f s j H x v → M.App G (M.op s u) v := by
  obtain ⟨_,ft,_⟩ := h.const_fun M.N h.zero_bit
  obtain ⟨v₀,hv₀,_,_⟩ := cover.1.2 _ (h.space_iff.mpr ft)
  obtain ⟨r,er⟩ := A.candidate_table S C H f j
  let P := fun t v => M.App r t v ∨ (¬ ∃ w, M.App r t w) ∧ v = v₀
  have tot (t) (ht : M.E t (h.prod S (h.space C D))) :
      ∃ v, M.E v D ∧ P t v ∧ ∀ w, M.E w D → P t w → w = v := by
    obtain ⟨s,u,_,_,rfl⟩ := h.prod_iff.mp ht
    by_cases active : ∃ v, M.App r (M.op s u) v
    · obtain ⟨v,rv⟩ := active
      obtain ⟨_,_,hv,cv⟩ := (er _ _ _).mp rv
      refine ⟨v,hv,.inl rv,?_⟩
      rintro w _ (rw|⟨no,_⟩)
      · exact A.candidate_unique cover sub diff ff ((er _ _ _).mp rw).2.2.2 cv
      · exact (no ⟨_,rv⟩).elim
    · exact ⟨v₀,hv₀,.inr ⟨active,rfl⟩,fun _ _ a =>
        (a.resolve_left fun e => active ⟨_,e⟩).2⟩
  obtain ⟨G,fg,eg⟩ := h.function _ _ P (by unfold P; zf_form) tot
  refine ⟨G,fg,?_⟩
  intro s x u v hs hx fu hv key full
  have hu := h.space_iff.mpr fu
  have rv := (er _ _ _).mpr ⟨hs,hu,hv,x,hx,key,full⟩
  exact (eg _ _).mpr ⟨h.op_mem.mpr ⟨hs,hu⟩,hv,.inl rv⟩

/-- The test occurring in the archived Factors predicate. -/
def FiberTest (f s j C G : V) (d : M.El (h.space I D)) :=
  ∃ u v, M.IsFun u C D ∧ M.Restriction d.val C u ∧
    M.App G (M.op s u) v ∧ M.Output f s d.val j v

theorem fiber_test_internal (f s j C G : V) :
    M.Internal (h.space I D) (FiberTest (h := h) (I := I) (D := D) f s j C G) := by
  refine h.intro_test _ (fun d => ∃ u v, M.E u (h.space C D) ∧ M.Restriction d C u ∧
    M.App G (M.op s u) v ∧ M.Output f s d j v) (by unfold Restriction Output; zf_form) ?_
  intro d
  unfold FiberTest
  exact exists_congr fun _ => exists_congr fun _ => and_congr h.space_iff Iff.rfl

/-- Read a conditional value from a factor that succeeds on almost every
completion. The retained tuple is fixed before inspecting the completion. -/
theorem fiber_from_test (cover : M.Cover q h.tape D) (sub : M.Sub C I)
    (diff : M.Diff I C H) {G : V}
    (fg : M.IsFun G (h.prod S (h.space C D)) D) (hs : M.E s S)
    (full : M.AE C (h.space C h.tape) fun x => M.AE H (h.space H h.tape) fun y =>
      ∀ w : M.El (h.space I h.tape), M.Sub x.val w.val → M.Sub y.val w.val →
        FiberTest f s j C G (A.draws.eval w)) :
    M.AE C (h.space C h.tape) fun x => ∃ v, M.E v D ∧ A.FiberAt f s j H x.val v := by
  intro k hk
  obtain ⟨O,co,hit⟩ := full k hk
  refine ⟨O,co,fun x => (hit x).imp_left ?_⟩
  intro good
  obtain ⟨u,fu,key⟩ := A.fiber_key cover sub diff (h.space_iff.mp x.property)
  obtain ⟨v,hv,_,un⟩ := fg.2 _ (h.op_mem.mpr ⟨hs,h.space_iff.mpr fu⟩)
  refine ⟨v,hv,?_⟩
  intro l hl
  obtain ⟨P,cp,ok⟩ := good l hl
  refine ⟨P,cp,fun y => (ok y).imp_left ?_⟩
  intro g w xw yw
  obtain ⟨u',v',fu',res,gv,out⟩ := g w xw yw
  have r := key _ _ (A.draws.rep.2 w) xw
  have eq : u' = u := h.fun_ext fu' fu fun _ _ _ e => (r _ _).mpr ((res _ _).mp e)
  subst u'
  exact un _ gv ▸ out

end ArrayData
end Ops.Model

namespace ZFAD
variable {R : V → V → Prop} (z : ZFAD R)
variable {I J D q a f s j K S L C H : V}
set_option maxHeartbeats 3000000

/-- For an internal degree test, full sections imply fullness when the
law decides that test. Otherwise the full complement would have full
sections too, contradicting properness on each of the two blocks. -/
theorem fiber_split_iff (A : z.model.ArrayData D q I a) (dec : A.ZeroOne)
    (sub : z.ops.Sub C I) (diff : z.ops.Diff I C H)
    {p : z.ops.El (z.model.space I D) → Prop} (cp : z.ops.Internal _ p) :
    A.Prob p ↔
      z.ops.AE C (z.model.space C z.model.tape) fun x =>
        z.ops.AE H (z.model.space H z.model.tape) fun y =>
          ∀ w : z.ops.El (z.model.space I z.model.tape),
            z.ops.Sub x.val w.val → z.ops.Sub y.val w.val → p (A.draws.eval w) := by
  have pull := z.model.map_pull (f := A.draws.eval) ⟨A.draw,A.draws.rep⟩ cp
  refine ⟨fun full => z.ae_split A.subset sub diff pull full,?_⟩
  intro sections
  have u := z.model.mass_ultra (A.ultra_iff.mpr ⟨A.meet,dec⟩)
  rcases u.decide p cp with yes|no
  · exact (A.exact_mass cp).mpr yes
  have neg := (A.exact_mass (z.model.test_not cp)).mpr no
  have bad := z.ae_split A.subset sub diff (z.model.test_not pull) neg
  have sc : z.ops.Sub C z.ops.N := fun i hi => A.subset i (sub i hi)
  have sh : z.ops.Sub H z.ops.N := fun i hi => A.subset i (((diff _).mp hi).1)
  obtain ⟨x,g,b⟩ := z.model.fiber_point (z.model.ae_meet sc sections bad)
  obtain ⟨y,ok,fail⟩ := z.model.fiber_point (z.model.ae_meet sh g b)
  obtain ⟨w,fw,xw,yw⟩ := z.model.dyadic_patch sub diff
    (z.model.space_iff.mp x.property) (z.model.space_iff.mp y.property)
  let r : z.ops.El (z.model.space I z.model.tape) := ⟨w,z.model.space_iff.mpr fw⟩
  exact (fail r xw yw (ok r xw yw)).elim

/-- One graph works simultaneously at every s where the conditional
constancy property holds. No incidence or resampling condition is needed. -/
theorem fiber_uniform (d : z.model.Degrees D q L)
    (A : z.model.ArrayData D q I a) (dec : A.ZeroOne)
    (ff : z.ops.IsFun f (z.model.prod S (z.model.space I D)) (z.model.space J D))
    (col : z.ops.Column I K j C) :
    ∃ G, z.ops.IsFun G (z.model.prod S (z.model.space C D)) D ∧
      ∀ s, R s S → A.FiberConst f s j C → A.Prob (fun y =>
        ∃ x v, z.ops.IsFun x C D ∧ z.ops.Restriction y.val C x ∧
          z.ops.App G (z.ops.op s x) v ∧ z.ops.Output f s y.val j v) := by
  have sub : z.ops.Sub C I := fun _ e => ((col _).mp e).1
  obtain ⟨H,diff⟩ := z.model.sep I (fun i => ¬ z.ops.E i C) (by zf_form)
  obtain ⟨G,fg,eg⟩ := A.fiber_graph d.cover sub diff ff j
  refine ⟨G,fg,?_⟩
  intro s hs cond
  have code := Ops.Model.ArrayData.fiber_test_internal (h := z.model)
    (I := I) (D := D) f s j C G
  apply (z.fiber_split_iff A dec sub diff code).mpr
  intro k hk
  obtain ⟨O,co,hit⟩ := cond H diff k hk
  refine ⟨O,co,fun x => (hit x).imp_left ?_⟩
  rintro ⟨v,hv,good⟩
  obtain ⟨u,fu,key⟩ := A.fiber_key d.cover sub diff (z.model.space_iff.mp x.property)
  have gv := eg _ _ _ _ hs x.property fu hv key good
  intro l hl
  obtain ⟨P,cp,ok⟩ := good l hl
  refine ⟨P,cp,fun y => (ok y).imp_left ?_⟩
  intro out w xw yw
  exact ⟨u,v,fu,key _ _ (A.draws.rep.2 w) xw,gv,out w xw yw⟩

/-- A graph succeeding at a single parameter implies conditional constancy
there, with no decision hypothesis on the input law. -/
theorem fiber_of_factor_test (d : z.model.Degrees D q L)
    (A : z.model.ArrayData D q I a) (sub : z.ops.Sub C I)
    {G : V} (fg : z.ops.IsFun G (z.model.prod S (z.model.space C D)) D) (hs : R s S)
    (ok : A.Prob fun y => ∃ x v, z.ops.IsFun x C D ∧ z.ops.Restriction y.val C x ∧
      z.ops.App G (z.ops.op s x) v ∧ z.ops.Output f s y.val j v) : A.FiberConst f s j C := by
  intro H diff
  have code := Ops.Model.ArrayData.fiber_test_internal (h := z.model)
    (I := I) (D := D) f s j C G
  have pull := z.model.map_pull (f := A.draws.eval) ⟨A.draw,A.draws.rep⟩ code
  exact A.fiber_from_test d.cover sub diff fg hs (z.ae_split A.subset sub diff pull ok)

theorem fiber_factors_iff (d : z.model.Degrees D q L)
    (A : z.model.ArrayData D q I a) (dec : A.ZeroOne)
    (ff : z.ops.IsFun f (z.model.prod S (z.model.space I D)) (z.model.space J D))
    (col : z.ops.Column I K j C) :
    A.Factors S L K f j C ↔ ∀ s, R s S → A.Pattern L K f s j → A.FiberConst f s j C := by
  constructor
  · rintro ⟨G,fg,eg⟩ s hs pat
    exact z.fiber_of_factor_test d A (fun _ e => ((col _).mp e).1) fg hs (eg _ hs pat)
  · intro cond
    obtain ⟨G,fg,eg⟩ := z.fiber_uniform d A dec ff col
    exact ⟨G,fg,fun s hs pat => eg s hs (cond s hs pat)⟩

end ZFAD
end IU872.ZF
