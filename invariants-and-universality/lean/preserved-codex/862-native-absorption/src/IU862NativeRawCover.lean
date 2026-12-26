import IU862NativeRawCompact

/-! The raw tests are independent of whichever representatives are
chosen locally to count the witnesses or decode one resulting branch. -/
open IU16410 IU823FO IU882 Classical
noncomputable section
namespace IU862.Native.Iteration.Raw
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3200000
set_option maxRecDepth 5000

variable {Γ : Type u} {A : Ctx M Γ}

theorem dRepresentsRows {I p r : Γ → M.obj} (dI : V A I) (dp : V A p) (dr : V A r) :
    D A (fun t => RepresentsRows M (I t) (p t) (r t)) := by
  apply (dMapsVar dI (V.const _) dr).and
  apply D.all
  let k := V.last A
  exact (k.mem dI.up).imp
    ((V.degree (RV.view (dr.up.rd k))).eq (dp.up.rd k))

theorem dGoodRaw (Pos : M.obj) {n : Γ → N M} {p r : Γ → M.obj}
    (dn : Num A n) (dp : V A p) (dr : V A r) :
    D A (fun t => GoodRaw M Pos (n t) (p t) (r t)) :=
  (dRepresentsRows dn.v dp dr).and (dr.mem ((V.const Pos).rd dn.v))

theorem dRawExtends (Pos : M.obj) {n : Γ → N M} {p : Γ → M.obj}
    (dn : Num A n) (dp : V A p) :
    D A (fun t => RawExtends M Pos (n t) (p t)) := by
  apply D.all
  apply D.imp (dGoodRaw Pos dn.up (vRestrict dn.up.v dp.up) (V.last A))
  apply D.ex
  exact (dGoodRaw Pos dn.up.up.s dp.up.up (V.last A.up)).and
    ((vRestrict dn.up.up.v (V.last A.up)).eq (V.last A).up)

def RawTest (M : Model.{u}) (Pos : M.obj) (n : N M) :=
  collect M fun p => M.mem p (Arrays M (S n).v) ∧ RawExtends M Pos n p

theorem raw_test_spec (Pos : M.obj) (n : N M) (p : M.obj) :
    M.mem p (RawTest M Pos n) ↔ M.mem p (Arrays M (S n).v) ∧ RawExtends M Pos n p :=
  collect_spec _ (sep _ (dRawExtends Pos (Num.const n) (V.root M))) _

theorem vRawTest (Pos : M.obj) {n : Γ → N M} (dn : Num A n) :
    V A (fun t => RawTest M Pos (n t)) := by
  apply V.spec (r:=fun t C => ∀ p, M.mem p C ↔
    M.mem p (Arrays M (S (n t)).v) ∧ RawExtends M Pos (n t) p)
  · apply D.all
    apply D.iff ((V.last _).mem (V.last A).up)
    exact ((V.last _).mem (vArrays dn.up.up.s.v)).and
      (dRawExtends Pos dn.up.up (V.last _))
  · exact fun t C => ⟨fun h => M.ext _ _ fun p => (h p).trans (raw_test_spec Pos _ _).symm,
      by rintro rfl; exact raw_test_spec Pos _⟩

theorem restrict_self_maps {I Y p : M.obj} (h : Maps M I Y p) : Restrict M I p = p := by
  apply M.ext
  intro z
  rw [restrict_graph,h.1]

/-- Actual local positive-extension input on raw real tuples.
Quantifiers mention no roster or representative-choice function. -/
def RawLocalFull (M : Model.{u}) (Pos W : M.obj) (n : N M) :=
  ∀ p, M.mem p (Arrays M n.v) → ∀ r, GoodRaw M Pos n p r →
    Big M W (fun y =>
      ∃ t, GoodRaw M Pos (S n) (Append M n p y) t ∧ Restrict M n.v t = r)

theorem raw_full_test_of_local {Pos Q W Q' : M.obj} {n : N M} (ad : AD M)
    (q : Ultra M (Arrays M n.v) Q) (w : Ultra M (Deg M) W)
    (q' : Ultra M (Arrays M (S n).v) Q') (e : ExtendLaw M n Q W Q')
    (localFull : RawLocalFull M Pos W n) : M.mem (RawTest M Pos n) Q' := by
  have sub : M.sub (RawTest M Pos n) (Arrays M (S n).v) :=
    fun p h => ((raw_test_spec Pos _ _).mp h).1
  apply (q'.big_iff sub).mp
  apply (extended_test q w q' e ((V.root M).mem (V.const _))).mpr
  apply q.all
  intro p hp
  have mp := (arrays_spec _ _).mp hp
  obtain ⟨R,bank⟩ := representative_bank_of_ad ad (nat_sub_omega _) mp
  let Bad := fun (a : N M) (y : M.obj) => GoodRaw M Pos n p (DecodePrefix M R n a) ∧
    ¬∃ s, GoodRaw M Pos (S n) (Append M n p y) s ∧ Restrict M n.v s = DecodePrefix M R n a
  have d : EnumDef M Bad := by
    intro Γ A a y da dy
    let r := vDecodePrefix R (Num.const n) da
    apply (dGoodRaw Pos (Num.const n) (V.const p) r).and
    apply D.neg
    apply D.ex
    exact (dGoodRaw Pos (Num.const (S n)) (vAppend (Num.const n) (V.const p) dy.up) (V.last A)).and
      ((vRestrict (V.const n.v) (V.last A)).eq r.up)
  have sm (a : N M) : Big M W (fun y => ¬ Bad a y) := by
    by_cases h : GoodRaw M Pos n p (DecodePrefix M R n a)
    · exact w.mono (localFull _ hp _ h) fun _ _ v z => z.2 v
    · exact w.all fun _ _ z => h z.1
  apply w.mono (countable_union_avoid w (no_free_omega_of_ad ad) d sm)
  intro y hy h
  apply (raw_test_spec Pos n _).mpr ⟨append_mem _ hp hy,?_⟩
  intro r good
  unfold GoodRaw at good
  rw [restrict_append_lower _ hp] at good
  have g := good.1
  rw [← restrict_self_maps mp] at g
  obtain ⟨a,_,ea⟩ := encode_raw_prefix bank (fun _ => id) g
  have k := h a
  rw [show Bad a y ↔ GoodRaw M Pos n p r ∧
    ¬∃ t, GoodRaw M Pos (S n) (Append M n p y) t ∧ Restrict M n.v t = r by unfold Bad; rw [ea]] at k
  exact Classical.byContradiction (fun no => k ⟨good,no⟩)

def StoredRawTest (M : Model.{u}) (Pos : M.obj) (n : N M) :=
  if n = 0 then Arrays M (0 : N M).v else RawTest M Pos (pred n)

theorem vStoredRawTest (Pos : M.obj) {n : Γ → N M} (dn : Num A n) :
    V A (fun t => StoredRawTest M Pos (n t)) :=
  V.ite (dn.eq (Num.const 0)) (V.const _) (vRawTest Pos dn.pred)

theorem storedRawTest_succ (Pos : M.obj) (n : N M) :
    StoredRawTest M Pos (S n) = RawTest M Pos n := by
  rw [StoredRawTest,ite_eq_right (sn _),pred_s]

def RawTestBank (M : Model.{u}) (Pos : M.obj) :=
  InternalGraph M M.omega (fun i => StoredRawTest M Pos (asN M i))

theorem rawTestBank_read (Pos : M.obj) (n : N M) :
    read M (RawTestBank M Pos) n.v = StoredRawTest M Pos n := by
  have g : GraphOn M M.omega (RawTestBank M Pos) (fun i => StoredRawTest M Pos (asN M i)) :=
    internal_graph_spec (vStoredRawTest Pos (Num.norm (V.root M)))
  rw [at_read g n.ok,asN_v]

theorem rawTestBank_maps (Pos : M.obj) :
    Maps M M.omega (M.power (M.power (M.power
      (M.power (M.sUnion (M.pair M.omega (Deg M))))))) (RawTestBank M Pos) := by
  have g : GraphOn M M.omega (RawTestBank M Pos) (fun i => StoredRawTest M Pos (asN M i)) :=
    internal_graph_spec (vStoredRawTest Pos (Num.norm (V.root M)))
  apply maps_of_graph g
  intro i _
  apply (M.power_spec _ _).mpr
  intro P hP
  apply (M.power_spec _ _).mpr
  intro z hz
  unfold StoredRawTest at hP
  split at hP
  · obtain ⟨a,ha,rfl⟩ := (((arrays_spec _ _).mp hP).1 z).mp hz
    exact (M.empty_spec _ ha).elim
  · have m := ((arrays_spec _ _).mp ((raw_test_spec Pos _ _).mp hP).1)
    obtain ⟨x,hx,rfl⟩ := (m.1 _).mp hz
    exact pair_bound (nat_sub_omega _ _ hx) (m.2 _ hx)

def ProjectsInto (M : Model.{u}) (K A : M.obj) :=
  ∀ x, M.mem x (Arrays M M.omega) → ∀ r, RepresentsRows M M.omega x r →
    M.mem r K → M.mem x A

/-- The literal full-prefix cover is produced from a coded closed raw
subset and positivity on its actual raw sections. Neither a global
choice of representatives nor a supplied branch/readback conclusion
is part of this statement. -/
theorem cover_of_raw_compact_sections (ad : AD M) {Pos K A Q W : M.obj}
    (root : M.mem M.empty (read M Pos (0 : N M).v))
    (closed : RowClosed M K) (witness : PrefixWitnessesIn M Pos K)
    (inEvent : ProjectsInto M K A)
    (weights : ∀ n : N M, Ultra M (Arrays M n.v) (read M Q n.v))
    (factors : ∀ n : N M, Ultra M (Deg M) (read M W n.v))
    (product : ∀ n : N M, ExtendLaw M n (read M Q n.v) (read M W n.v) (read M Q (S n).v))
    (localFull : ∀ n : N M, RawLocalFull M Pos (read M W n.v) n) :
    FullPrefixCover M Q A (RawTestBank M Pos) := by
  refine ⟨⟨_,rawTestBank_maps Pos⟩,?_,?_⟩
  · intro n
    rcases casesN n with rfl|⟨k,rfl⟩
    · rw [rawTestBank_read,StoredRawTest,ite_eq_left rfl]
      exact ⟨fun _ => id,(weights 0).top⟩
    · rw [rawTestBank_read,storedRawTest_succ]
      exact ⟨fun p h => ((raw_test_spec Pos k p).mp h).1,
        raw_full_test_of_local ad (weights k) (factors k) (weights (S k)) (product k) (localFull k)⟩
  · intro x hx all
    have steps (n : N M) : RawExtends M Pos n (Restrict M (S n).v x) := by
      have h := all (S n)
      rw [rawTestBank_read,storedRawTest_succ,raw_test_spec] at h
      exact h.2
    obtain ⟨r,rep,hr⟩ := raw_closed_witness ad hx root closed witness steps
    exact inEvent x hx r rep hr


/-- Supply actual compact positive-section data for each represented
full event. Uniqueness uses the already proved countable completeness
and does not assume a numerical representative coding at all. -/
theorem uniqueness_from_raw_compact_sections (ad : AD M) {R U Q W : M.obj}
    (r : Ultra M (Arrays M M.omega) R) (u : Ultra M (Arrays M M.omega) U)
    (same : InitialLaw M U Q)
    (weight : ∀ n : N M, Ultra M (Arrays M n.v) (read M Q n.v))
    (factor : ∀ n : N M, Ultra M (Deg M) (read M W n.v))
    (product : ∀ n : N M, ExtendLaw M n (read M Q n.v) (read M W n.v) (read M Q (S n).v))
    (compact : ∀ A, M.mem A R → ∃ Pos K,
      M.mem M.empty (read M Pos (0 : N M).v) ∧ RowClosed M K ∧ PrefixWitnessesIn M Pos K ∧
      ProjectsInto M K A ∧ ∀ n : N M, RawLocalFull M Pos (read M W n.v) n) : U = R := by
  apply finite_marginal_uniqueness_of_ad_cover ad r u same
  intro A hA
  obtain ⟨Pos,K,zero,c,w,p,e⟩ := compact A hA
  exact ⟨RawTestBank M Pos,cover_of_raw_compact_sections ad zero c w p weight factor product e⟩


/-- A concrete open negative witness consists of finitely many row
bit cylinders, encoded inside the model by one finite word table. -/
def InRowCylinder (M : Model.{u}) (r : M.obj) (n : N M) (words : M.obj) :=
  ∀ i : N M, i < n →
    IU821FO.InCyl (view M (read M r i.v)) (val M words i)

def CodedClosedRows (M : Model.{u}) (K O : M.obj) :=
  ∀ r, Maps M M.omega (C M) r →
    (¬ M.mem r K ↔ ∃ n : N M, ∃ words, M.atPair O n.v words ∧ InRowCylinder M r n words)

/-- Negative information is actual bit-prefix information; a witness
sharing the whole finite row prefix necessarily satisfies it too. -/
theorem rowClosed_of_coded_negative {K O : M.obj} (coded : CodedClosedRows M K O) :
    RowClosed M K := by
  intro r hr close
  apply Classical.byContradiction
  intro bad
  obtain ⟨n,words,mark,yes⟩ := (coded r hr).mp bad
  obtain ⟨t,ht,hm,e⟩ := close n
  apply ((coded t hm).mpr ⟨n,words,mark,?_⟩) ht
  intro i hi
  have eq := congrArg (fun p => read M p i.v) e
  rw [at_read (restrict_graph n.v t) hi,at_read (restrict_graph n.v r) hi] at eq
  rw [eq]
  exact yes i hi

theorem uniqueness_from_raw_coded_compact (ad : AD M) {R U Q W : M.obj}
    (r : Ultra M (Arrays M M.omega) R) (u : Ultra M (Arrays M M.omega) U)
    (same : InitialLaw M U Q)
    (weight : ∀ n : N M, Ultra M (Arrays M n.v) (read M Q n.v))
    (factor : ∀ n : N M, Ultra M (Deg M) (read M W n.v))
    (product : ∀ n : N M, ExtendLaw M n (read M Q n.v) (read M W n.v) (read M Q (S n).v))
    (compact : ∀ A, M.mem A R → ∃ Pos K O,
      M.mem M.empty (read M Pos (0 : N M).v) ∧ CodedClosedRows M K O ∧ PrefixWitnessesIn M Pos K ∧
      ProjectsInto M K A ∧ ∀ n : N M, RawLocalFull M Pos (read M W n.v) n) : U = R := by
  apply uniqueness_from_raw_compact_sections ad r u same weight factor product
  intro A hA
  obtain ⟨Pos,K,_,h,c,s,p,q⟩ := compact A hA
  exact ⟨Pos,K,h,rowClosed_of_coded_negative c,s,p,q⟩

end IU862.Native.Iteration.Raw
end
