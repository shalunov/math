import IU311InternalOrdinalPatterns

open IU16410 IU823FO
noncomputable section
namespace IU311Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 7900

theorem transformed_vector {P K t : M.obj} {n : N M} (raw : Raw M P K) (ht : Vector M n.v t) :
    Vector M n.v (act M (build M (rawBank M P)) n.v t) := by
  have e := act_spec (build M (rawBank M P)) n.v t
  refine ⟨e.1,fun i hi => ?_⟩
  rw [e.2 i hi]
  exact ((from_raw raw).2.2.1 _ (ht.2 _ hi)).1

theorem realize_pattern {P K G t : M.obj} {q n : N M} (raw : Raw M P K)
    (ht : Vector M n.v t) (he : patternColumns M q = shapeRoster M n.v t)
    (good : RawGoodSections M (patternDomain M q) G P) :
    ∃ x, RealizesBoard M (patternDomain M q) n.v (act M (build M (rawBank M P)) n.v t)
      (patternLayout M q) G x := by
  obtain ⟨E,_,enum⟩ := padded_union_candidates n.ok (transformed_vector raw ht)
  exact actual_realizing_board raw ht (pattern_occupied he) (pattern_rich q) (fun _ h k => pattern_covers he h k)
    good (pattern_numbered q).1 (pattern_numbered q).2 (E:=E) (fun v h => ((enum v).mp h).2)

theorem enumeration_of_realization {d n t' layout G x : M.obj}
    (h : RealizesBoard M d n t' layout G x) : Enumerates M d layout n t' x := by
  refine ⟨h.array,h.injective,h.color,fun v hv => ?_⟩
  obtain ⟨_,i,pair⟩ := (mem_values _ _).mp ((h.range v).mpr hv)
  obtain ⟨k,hk,eq⟩ := (h.array.1 _).mp pair
  obtain ⟨rfl,e⟩ := op_inj eq
  exact ⟨i,hk,e.symm⟩

theorem ordinal_reply_from_copy {I ar Ops P K t G : M.obj} {q : N M} (raw : Raw M P K)
    (good : RawGoodSections M (patternDomain M q) G P)
    (delivers : ∀ x, Fits M (patternDomain M q) M.empty x → Pass M G x → ordPatternTarget M I ar Ops q x)
    (j : M.obj) (hj : M.mem j I) (arity : read M ar j = (lo q).v)
    (ht : Vector M (lo q).v t) (it : Injects M (lo q).v t)
    (he : patternColumns M q = shapeRoster M (lo q).v t) :
    ∃ o, GenericReply M (patternDomain M q) (lo q).v (read M Ops j) (patternLayout M q) o ∧
      read M (read M Ops j) (act M (build M (rawBank M P)) (read M ar j) t) = o := by
  obtain ⟨x,realized⟩ := realize_pattern raw ht he good
  obtain ⟨o,ro,ev⟩ := delivers x ⟨realized.array,empty_sub _⟩ realized.tests j hj arity
  refine ⟨o,ro,?_⟩
  rw [arity,← raw_observed raw ht it (enumeration_of_realization realized)]
  exact ev

/-- The full ordinal-valued arm of the original Theorem 3.1.1 inside
every supplied membership model of AD: choose one actual injection
with a Borel lift, preserving every finite shape and simultaneously
canonizing all original well-ordered ordinal operations. No assumption
of an ordinal producer, raw pool, or realization is left. -/
theorem internal_ordinal_3_1_1 (ad : AD M) : Ordinal311 M := by
  intro I ar Ops fam
  let Dms := patternDomains M
  let Ns := patternNumbers M
  let Q (q x : M.obj) := ordPatternTarget M I ar Ops (asN M q) x
  have fi (q : N M) : Injects M (read M Dms q.v) (read M Ns q.v) := by
    rw [patternDomains_read,patternNumbers_read]
    exact (pattern_numbered q).1
  have toN (q : N M) : ∀ i, M.mem i (read M Dms q.v) → M.mem (read M (read M Ns q.v) i) M.omega := by
    rw [patternDomains_read,patternNumbers_read]
    exact (pattern_numbered q).2
  have de : D (base M).up (fun s => Q s.1 s.2) :=
    dOrdPatternTarget (Num.norm (V.root M)).up (V.last (base M))
  have per (q : N M) : Residual M (read M Dms q.v) M.empty (Q q.v) := by
    rw [patternDomains_read]
    unfold Q
    rw [asN_v]
    exact ordinal_pattern_residual ad fam q
  obtain ⟨Gs,_,rows⟩ := actual_choose_varying_tests ad fi toN Q de per
  obtain ⟨P,K,_,raw,allGood⟩ := actual_family_raw_good_sections fi toN (fun q => (rows q).1)
  refine ⟨build M (rawBank M P),lift M (rawBank M P),from_raw raw.raw,?_⟩
  intro j hj t u ht hu it iu same
  let n : N M := ⟨read M ar j,(fam.2.2.2 j hj).1⟩
  obtain ⟨q,nq,shape⟩ := pattern_real_shape (n:=n) (t:=t)
  have a : read M ar j = (lo q).v := (congrArg N.v nq).symm
  have sameShape := same_shapeRoster same
  have ct : patternColumns M q = shapeRoster M (lo q).v t := by rw [nq]; exact shape
  have cu : patternColumns M q = shapeRoster M (lo q).v u := by rw [nq]; exact shape.trans sameShape
  have good := allGood q
  rw [patternDomains_read] at good
  have applies := (rows q).2
  rw [patternDomains_read] at applies
  have use (x : M.obj) (hx : Fits M (patternDomain M q) M.empty x)
      (p : Pass M (read M Gs q.v) x) : ordPatternTarget M I ar Ops q x := by
    have e := applies x hx p
    unfold Q at e
    rwa [asN_v] at e
  obtain ⟨r,gr,tr⟩ := ordinal_reply_from_copy raw.raw good use j hj a (a ▸ ht) (a ▸ it) ct
  obtain ⟨s,gs,us⟩ := ordinal_reply_from_copy raw.raw good use j hj a (a ▸ hu) (a ▸ iu) cu
  obtain ⟨_,_,_,rt,st⟩ := meet_two (marked_category_of_AD ad (empty_mark M (patternDomain M q))
    (pattern_numbered q).1 (pattern_numbered q).2) (whole_patch (empty_mark M (patternDomain M q))) gr.2 gs.2
  exact tr.trans (rt.symm.trans (st.trans us.symm))

theorem native_ordinal_owner : OrdinalOnly.{u} := fun _ ad => internal_ordinal_3_1_1 ad

end IU311Internal

#print axioms IU311Internal.internal_ordinal_3_1_1
#print axioms IU311Internal.native_ordinal_owner
