import IU311InternalWideTargets

open IU16410 IU823FO
noncomputable section
namespace IU311Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2950000
set_option maxRecDepth 9600

def widePatternDomains (M : Model.{u}) :=
  tab M M.omega (fun t => widePattern M (asN M t))
def widePatternNumbers (M : Model.{u}) :=
  tab M M.omega (fun t => wideNumber M (asN M t))

theorem widePatternDomains_read (q : N M) : read M (widePatternDomains M) q.v = widePattern M q := by
  have e := (tab_spec _ (vWiderDomain (vPatternDomain (Num.norm (V.root M))))).2 q.v q.ok
  rwa [asN_v] at e

theorem widePatternNumbers_read (q : N M) : read M (widePatternNumbers M) q.v = wideNumber M q := by
  let k := Num.norm (V.root M)
  have e := (tab_spec _ (vWiderNumber (vPatternDomain k) (vPatternNumber k))).2 q.v q.ok
  rwa [asN_v] at e

def RealizedWide (M : Model.{u}) (I ar L J len O K e : M.obj) (q : N M) (t : M.obj)
    (r : Real M) (x : M.obj) :=
  let d := patternDomain M q
  let n := (lo q).v
  Enumerates M d (patternLayout M q) n (act M e n t) x ∧
  ordPatternTarget M J len O q x ∧
  (∀ i, M.mem i I → read M ar i = n → PatternWitnessed M d (listAtPattern M ar L q i) x) ∧
  ∀ i, M.mem i I → ¬ M.mem (read M K r.v) (read M (listAtPattern M ar L q i) x)

theorem wide_pattern_realization {I ar L J len O G P K : M.obj} (q : N M)
    (original : Raw M P K) (good : RawGoodSections M (widePattern M q) G P)
    (hit : ∀ x, Fits M (widePattern M q) M.empty x → Pass M G x → WidePatternTarget M I ar L J len O q x)
    (t : M.obj) (ht : Vector M (lo q).v t) (shape : patternColumns M q = shapeRoster M (lo q).v t) (r : Real M) :
    ∃ x, RealizedWide M I ar L J len O (firstPool M P) (build M (rawBank M (laterPools M P))) q t r x := by
  let d := patternDomain M q
  let a := M.singleton M.empty
  let z := view M (read M (firstPool M P) r.v)
  let p := oneBoard M M.empty z
  let sp : Split M (widePattern M q) a d := extra_split (empty_not_pattern q)
  have pin := pinned_bank_same_raw (empty_not_pattern q) original good r
  obtain ⟨x,found⟩ := realize_pattern (raw_tail original) ht shape pin.2
  let full := glue M (widePattern M q) a p x
  have px : ArrayOn M a p := (oneBoard_valid _ _).1
  have fx : Fits M (widePattern M q) M.empty full := sp.fits px found.array
  have fp : Pass M G full := by
    intro j
    have h := found.tests j
    rw [pinnedBank_read] at h
    exact (tail_iff found.array _ _ _ _).mp h
  have h := hit full fx fp
  have re : read M full M.empty = read M (firstPool M P) r.v := by
    rw [read_glue_left sp _ _ _ ((singleton_iff _ _).mpr rfl),singleton_read]
    have valid := (original.runs 0).2.2.1 _ ((real_iff _ _).mpr ⟨r,rfl⟩)
    obtain ⟨b,hb⟩ := (real_iff _ _).mp valid
    unfold z firstPool
    rw [hb,view_eq]
  dsimp only [WidePatternTarget] at h
  have aeq : fixSlots M d full = x := fixed_glue_right sp found.array
  rw [aeq,re] at h
  exact ⟨x,enumeration_of_realization found,h⟩

theorem actual_joint_patterns {I ar L J len O : M.obj} (ad : AD M)
    (fam : Family M I ar L (Xh M)) (ord : Family M J len O M.Ordinal) :
    ∃ P K, Raw M P K ∧ ∀ (q : N M) t, Vector M (lo q).v t →
      patternColumns M q = shapeRoster M (lo q).v t → ∀ r : Real M,
        ∃ x, RealizedWide M I ar L J len O K (build M (rawBank M P)) q t r x := by
  let Ds := widePatternDomains M
  let Ns := widePatternNumbers M
  let W (q x : M.obj) := WidePatternTarget M I ar L J len O (asN M q) x
  have fi (q : N M) : Injects M (read M Ds q.v) (read M Ns q.v) := by
    rw [widePatternDomains_read,widePatternNumbers_read]
    exact (wide_pattern_numbered q).1
  have fn' (q : N M) : ∀ i, M.mem i (read M Ds q.v) → M.mem (read M (read M Ns q.v) i) M.omega := by
    rw [widePatternDomains_read,widePatternNumbers_read]
    exact (wide_pattern_numbered q).2
  have dc : D (base M).up (fun a => W a.1 a.2) :=
    dWidePatternTarget (Num.norm (V.root M)).up (V.last (base M))
  have res (q : N M) : Residual M (read M Ds q.v) M.empty (W q.v) := by
    rw [widePatternDomains_read]
    unfold W
    rw [asN_v]
    exact wide_pattern_residual ad fam ord q
  obtain ⟨Gs,_,bank⟩ := actual_choose_varying_tests ad fi fn' W dc res
  obtain ⟨P,K,_,raw,test⟩ := actual_family_raw_good_sections fi fn' (fun q => (bank q).1)
  refine ⟨laterPools M P,firstPool M P,raw_tail raw.raw,fun q t ht shape r => ?_⟩
  have good := test q
  rw [widePatternDomains_read] at good
  have get := (bank q).2
  rw [widePatternDomains_read] at get
  refine wide_pattern_realization q raw.raw good (fun x hx p => ?_) t ht shape r
  have out := get x hx p
  unfold W at out
  rwa [asN_v] at out

/-- One actual internal copy, simultaneously for all ordinal
observations, every list, and one Cantor set omitted by all lists.
Every listed value is witnessed by the original finite marked
identity on an actual presentation of that same copy. -/
theorem actual_ordinal_omit_and_witness {I ar L J len O : M.obj} (ad : AD M)
    (fam : Family M I ar L (Xh M)) (ord : Family M J len O M.Ordinal) :
    ∃ e lift K, Copy M e lift ∧ OrdinalAnswers M J len O e ∧ EmbedsCantor M K ∧
      (∀ r, M.mem r (Cantor M) → ¬ Occurs M I ar L e (read M K r)) ∧
      ∀ (q : N M) t, Vector M (lo q).v t → patternColumns M q = shapeRoster M (lo q).v t →
        ∀ r : Real M, ∃ x, RealizedWide M I ar L J len O K e q t r x := by
  obtain ⟨P,K,raw,joint⟩ := actual_joint_patterns ad fam ord
  let e := build M (rawBank M P)
  refine ⟨e,_,K,from_raw raw,?_,raw.extra,?_,joint⟩
  · intro j hj t u ht hu it iu same
    let n : N M := ⟨read M len j,(ord.2.2.2 j hj).1⟩
    obtain ⟨q,lq,hq⟩ := pattern_real_shape (n:=n) (t:=t)
    have a : read M len j = (lo q).v := (congrArg N.v lq).symm
    have ht' : Vector M (lo q).v t := a ▸ ht
    have hu' : Vector M (lo q).v u := a ▸ hu
    have ct : patternColumns M q = shapeRoster M (lo q).v t := by rw [lq]; exact hq
    have cu : patternColumns M q = shapeRoster M (lo q).v u := by rw [lq]; exact hq.trans (same_shapeRoster same)
    let r := view M M.empty
    obtain ⟨x,hx⟩ := joint q t ht' ct r
    obtain ⟨y,hy⟩ := joint q u hu' cu r
    obtain ⟨b,gb,rb⟩ := hx.2.1 j hj a
    obtain ⟨c,gc,rc⟩ := hy.2.1 j hj a
    rw [raw_observed raw ht' (a ▸ it) hx.1] at rb
    rw [raw_observed raw hu' (a ▸ iu) hy.1] at rc
    obtain ⟨_,_,_,lb,lc⟩ := meet_two (marked_category_of_AD ad (empty_mark M (patternDomain M q))
      (pattern_numbered q).1 (pattern_numbered q).2) (whole_patch (empty_mark M (patternDomain M q))) gb.2 gc.2
    rw [a]
    exact rb.trans (lb.symm.trans (lc.trans rc.symm))
  · intro r hr non
    obtain ⟨j,hj,t,ht,it,inL⟩ := non
    let n : N M := ⟨read M ar j,(fam.2.2.2 j hj).1⟩
    obtain ⟨q,lq,hq⟩ := pattern_real_shape (n:=n) (t:=t)
    have a : read M ar j = (lo q).v := (congrArg N.v lq).symm
    have ht' : Vector M (lo q).v t := a ▸ ht
    have ct : patternColumns M q = shapeRoster M (lo q).v t := by rw [lq]; exact hq
    obtain ⟨r',er⟩ := (real_iff _ _).mp hr
    subst r
    obtain ⟨x,hx⟩ := joint q t ht' ct r'
    have no := hx.2.2.2 j hj
    rw [listAtPattern_matches a _ hx.1.1,raw_observed raw ht' (a ▸ it) hx.1] at no
    rw [InList,a] at inL
    exact no inL

end IU311Internal

#print axioms IU311Internal.actual_joint_patterns
#print axioms IU311Internal.actual_ordinal_omit_and_witness
