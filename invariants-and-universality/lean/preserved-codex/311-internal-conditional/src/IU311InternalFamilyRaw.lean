import IU311InternalMarkLimit

open IU16410 IU823FO
noncomputable section
namespace IU311Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 1900000
set_option maxRecDepth 7200

variable {Γ : Type u} {A : Ctx M Γ} {d f G : Γ → M.obj}

theorem vSlotInverseAll {k : Γ → N M} (hd : V A d) (hf : V A f) (hk : Num A k) :
    V A (fun s => slotInverse M (d s) (f s) (k s)) := by
  unfold slotInverse
  apply V.pick (V.const _)
  exact ((V.last A).mem hd.up).and ((hf.up.rd (V.last A)).eq hk.v.up)

theorem vFinitePartAll {n w : Γ → N M} (hd : V A d) (hf : V A f) (hn : Num A n) (hw : Num A w) :
    V A (fun t => finitePart M (d t) (f t) (n t) (w t)) := by
  unfold finitePart
  apply vCut hd
  apply D.exN
  let i := Num.norm (V.last A.up)
  exact (i.lt hn.up.up).and ((vSlotInverseAll hd.up.up hf.up.up (hw.up.up.look i)).eq (V.last A).up)

theorem vFiniteComplementAll {a : Γ → M.obj} (hd : V A d) (ha : V A a) :
    V A (fun t => finiteComplement M (d t) (a t)) :=
  vCut hd (D.neg ((V.last A).mem ha.up))

theorem vFiniteSpoolAll {n w : Γ → N M} (hd : V A d) (hf : V A f) (hn : Num A n) (hw : Num A w) :
    V A (fun t => finiteSpool M (d t) (f t) (n t) (w t)) :=
  vTab hn.v (vSlotInverseAll hd.up hf.up (hw.up.look (Num.norm (V.last A))))

theorem vCodedPatchAll {code : Γ → N M} (hd : V A d) (hf : V A f) (hc : Num A code) :
    V A (fun t => codedPatch M (d t) (f t) (code t)) := by
  unfold codedPatch
  apply vCut (vBoards hd)
  unfold CodedCylinder
  apply D.allN
  let i := Num.norm (V.last A.up)
  let k := hc.up.up.look i
  let sl := vSlotInverseAll hd.up.up hf.up.up k.lo
  exact (i.lt hc.up.up.lo).imp ((sl.mem hd.up.up).and
    ((hf.up.up.rd sl).eq k.lo.v |>.and (IU821FO.inCylD (RV.view ((V.last A).up.rd sl)) k.hi)))

theorem vProjectionTestAll {m w j k : Γ → N M} (hd : V A d) (hf : V A f) (hG : V A G)
    (hm : Num A m) (hw : Num A w) (hj : Num A j) (hk : Num A k) :
    V A (fun t => projectionTest M (d t) (f t) (G t) (m t) (w t) (j t) (k t)) := by
  unfold projectionTest
  let n := hm.s
  let a := vFinitePartAll hd hf n hw
  let b := vFiniteComplementAll hd a
  let p := vFiniteSpoolAll hd hf n hw
  let P := vCodedPatchAll b hf hk
  let U := hG.rd hj.v
  have hp : D A (fun t => Patch M (finiteComplement M (d t) (finitePart M (d t) (f t) (S (m t)) (w t)))
      M.empty (codedPatch M (finiteComplement M (d t) (finitePart M (d t) (f t) (S (m t)) (w t))) (f t) (k t))) :=
    (dOpen b (V.const _) P).and
      (.ex ((dFits b.up (V.const _) (V.last _)).and ((V.last _).mem P.up)))
  exact V.ite ((dSmall a).and ((dFiniteRoster a n p).and hp))
    (vRosterOpenAll n a p (vProjection hd a b P U)) (vBoards n.v)

def familyTestAt (M : Model.{u}) (Dms Ns Gs : M.obj) (k : N M) :=
  let m := lo k
  let q := lo (hi k)
  let w := lo (hi (hi k))
  let j := lo (hi (hi (hi k)))
  let p := hi (hi (hi (hi k)))
  projectionTest M (read M Dms q.v) (read M Ns q.v) (read M Gs q.v) m w j p

def familyProjectionTable (M : Model.{u}) (Dms Ns Gs : M.obj) :=
  tab M M.omega fun k => familyTestAt M Dms Ns Gs (asN M k)

theorem familyTestAt_def {Dms Ns Gs : M.obj} {k : Γ → N M} (hk : Num A k) :
    V A (fun s => familyTestAt M Dms Ns Gs (k s)) := by
  let q := hk.hi.lo.v
  exact vProjectionTestAll ((V.const Dms).rd q) ((V.const Ns).rd q) ((V.const Gs).rd q)
    hk.lo hk.hi.hi.lo hk.hi.hi.hi.lo hk.hi.hi.hi.hi

theorem familyProjectionTable_read (Dms Ns Gs : M.obj) (m q w j k : N M) :
    read M (familyProjectionTable M Dms Ns Gs) (cp m (cp q (cp w (cp j k)))).v =
      projectionTest M (read M Dms q.v) (read M Ns q.v) (read M Gs q.v) m w j k := by
  have e := (tab_spec M.omega (familyTestAt_def (Dms:=Dms) (Ns:=Ns) (Gs:=Gs) (Num.norm (V.root M)))).2
    _ (cp m (cp q (cp w (cp j k)))).ok
  unfold familyTestAt at e
  rwa [asN_v,lo_cp,hi_cp,lo_cp,hi_cp,lo_cp,hi_cp,lo_cp,hi_cp] at e

theorem familyProjectionTable_open_dense {Dms Ns Gs : M.obj}
    (test : ∀ q : N M, Tests M (read M Dms q.v) M.empty (read M Gs q.v)) (m c : N M) :
    OpenRel M (S m).v M.empty (read M (familyProjectionTable M Dms Ns Gs) (cp m c).v) ∧
    DenseRel M (S m).v M.empty (read M (familyProjectionTable M Dms Ns Gs) (cp m c).v) := by
  have e := (tab_spec M.omega (familyTestAt_def (Dms:=Dms) (Ns:=Ns) (Gs:=Gs) (Num.norm (V.root M)))).2
    _ (cp m c).ok
  unfold familyTestAt at e
  rw [asN_v,lo_cp,hi_cp] at e
  change read M (familyProjectionTable M Dms Ns Gs) (cp m c).v = _ at e
  rw [e]
  exact projectionTest_open_dense (test (lo c)) _ _ _ _

theorem empty_mark_tail_dense {d a x U : M.obj} (ha : a = M.empty) (h : DenseRel M d M.empty U) :
    DenseRel M (finiteComplement M d a) M.empty (tailSet M d a (finiteComplement M d a) x U) := by
  subst a
  let b := finiteComplement M d M.empty
  have db : b = d := M.ext _ _ fun i => (mem_finiteComplement M.empty i).trans
      (and_iff_left (M.empty_spec i))
  change DenseRel M b M.empty (tailSet M d M.empty b x U)
  rw [db]
  have glue_eq (z : M.obj) (hz : ArrayOn M d z) : glue M d M.empty x z = z := by
    apply On.ext (glue_spec _ _ _ _).1 hz.1
    intro i hi
    rw [(glue_spec _ _ _ _).2 _ hi,ite_eq_right (M.empty_spec _)]
  intro y hy q hq qd width
  obtain ⟨z,hz,match',e⟩ := h y hy q hq qd width
  exact ⟨z,hz,match',(tail_iff hz.1 _ _ _ _).mpr (by rwa [glue_eq _ hz.1])⟩

/-- One actual disjoint dense Cantor family works for every layout in
the coded internal omega-family, not a separately chosen copy per
argument pattern. Each row's real finite-mark good sections are dense. -/
theorem actual_family_raw_good_sections {Dms Ns Gs : M.obj}
    (fi : ∀ q : N M, Injects M (read M Dms q.v) (read M Ns q.v))
    (fn' : ∀ q : N M, ∀ i, M.mem i (read M Dms q.v) → M.mem (read M (read M Ns q.v) i) M.omega)
    (test : ∀ q : N M, Tests M (read M Dms q.v) M.empty (read M Gs q.v)) :
    ∃ P K f, GenericRawPool M (boardTable M (familyProjectionTable M Dms Ns Gs)) P K f ∧
      ∀ q : N M, RawGoodSections M (read M Dms q.v) (read M Gs q.v) P := by
  obtain ⟨P,K,f,raw,pass⟩ := finite_board_raw_tests (familyProjectionTable M Dms Ns Gs)
    (familyProjectionTable_open_dense test)
  refine ⟨P,K,f,raw,fun q a x small sub hx pool inj j => ?_⟩
  let d := read M Dms q.v
  let s := read M Ns q.v
  let b := finiteComplement M d a
  have hl : Split M d a b := complement_splits sub
  refine ⟨tail_open hl hx ((test q).2 j).1,?_⟩
  obtain ⟨n,p,roster⟩ := finite_roster small
  rcases casesN n with hzero|⟨m,hm⟩
  · subst n
    have ea : a = M.empty := by
      apply M.ext
      intro y
      refine ⟨fun e => ?_,fun e => (M.empty_spec _ e).elim⟩
      obtain ⟨i,hi,_⟩ := (roster.range y).mp e
      exact (M.empty_spec _ hi).elim
    exact empty_mark_tail_dense ea ((test q).2 j).2
  · subst n
    obtain ⟨tags,vals,td,vd,paired,e⟩ := encoded_physical raw roster hx pool inj
    apply density_of_all_projections (fi q) (fn' q) sub hx
    intro k hk
    have t := (pass m (cp q (cp (slotRosterWord M s p (S m)) (cp j k))) tags vals td vd paired).2
    rw [familyProjectionTable_read,e] at t
    exact projectionTest_recovers (fi q) (fn' q) small sub roster hx j k hk t

end IU311Internal

#print axioms IU311Internal.familyProjectionTable_open_dense
#print axioms IU311Internal.actual_family_raw_good_sections
