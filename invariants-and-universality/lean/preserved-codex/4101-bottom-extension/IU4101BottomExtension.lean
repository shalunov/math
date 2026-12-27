import IU4101BottomRecords
import IU311InternalRealizeFinite
import IU311InternalRealSections

open IU16410 IU823FO IU4101ADRecoding IU4101BottomWords IU4101BottomRecords Classical
noncomputable section
namespace IU4101BottomExtension
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 10000000
set_option maxRecDepth 8500
local instance instModelMem (M : Model.{u}) : Membership M.obj M.obj := membership M

def ordinary (P z D x : M.obj) :=
  ∃ m n : N M, ∃ w, n ≠ 0 ∧ Word n w ∧ (∀ i, M.mem i n.v → letters z D (read M w i)) ∧
    x = payload P m n w

theorem ordinary_code {P z D x : Γ → M.obj} (dP : V A P) (dz : V A z) (dD : V A D)
    (dx : V A x) : IU823FO.D A (fun t => ordinary (P t) (z t) (D t) (x t)) := by
  apply IU823FO.D.exN
  apply IU823FO.D.exN
  apply IU823FO.D.ex
  let m := (Num.norm (V.last A)).up.up
  let n := (Num.norm (V.last A.up)).up
  let w := V.last A.up.up
  apply IU823FO.D.and ((n.eq (Num.const 0)).neg)
  apply IU823FO.D.and (IU311Internal.dArray n.v w)
  apply IU823FO.D.and _ (dx.up.up.up.eq (payload_code dP.up.up.up m n w))
  apply IU823FO.D.all
  let j := V.last A.up.up.up
  exact (j.mem n.v.up).imp (letters_code dz.up.up.up.up dD.up.up.up.up (w.up.rd j))

theorem ordinary_record {P z D x : M.obj} (h : ordinary P z D x) : PrintedRecord P z D x := by
  obtain ⟨m,n,w,_,a,b,e⟩ := h
  exact ⟨m,n,w,a,b,e⟩

theorem printed_pool {P z D x : M.obj} (h : PrintedRecord P z D x) :
    IU311Internal.InPool M P x := by
  obtain ⟨m,n,w,_,_,rfl⟩ := h
  exact payload_in_pool P m n w

theorem fresh_ordinary {P K z D x forbidden : M.obj} (raw : IU311Internal.Raw M P K)
    (hx : M.mem x (IU311Internal.Cantor M)) (width : N M) (small : IU311Internal.Small M forbidden) :
    ∃ y, ordinary P z D y ∧ IU311Internal.Near M width x y ∧ ¬ M.mem y forbidden := by
  let w := IU311Internal.unary M (dummy M).v
  have d : letters z D (dummy M).v := ⟨0,(congrArg Real.v (name_read_dummy z D)).symm⟩
  have ⟨hw,atW⟩ := single_letter_word d
  have h (m : N M) : M.mem (payload P m 1 w) (IU311Internal.Cantor M) := payload_real raw m 1 w
  obtain ⟨lo,avoid⟩ := small.bound (fun m => payload P m 1 w)
    (payload_code (V.const P) (Num.norm (V.root M)) (Num.const 1) (V.const w))
    (fun i j eq => (payload_readback raw hw hw eq).1)
  obtain ⟨m,l,all⟩ := dense_raw_payloads raw hx width lo
  exact ⟨payload P m 1 w,⟨m,1,w,nz,hw,fun i hi => (atW _ hi).symm ▸ d,rfl⟩,all _ _,avoid m l⟩

def allowedOn (P z D x i : M.obj) (width : N M) :=
  IU311Internal.cut M (IU311Internal.Cantor M)
    (fun r => ordinary P z D r ∧ IU311Internal.Near M width (read M x i) r)

theorem allowed_code {P z D x i : Γ → M.obj} {n : Γ → N M}
    (dP : V A P) (dz : V A z) (dD : V A D) (dx : V A x) (di : V A i) (dn : Num A n) :
    V A (fun t => allowedOn (P t) (z t) (D t) (x t) (i t) (n t)) := by
  apply IU311Internal.vCut (V.const _)
  apply IU823FO.D.and (ordinary_code dP.up dz.up dD.up (V.last A))
  unfold IU311Internal.Near
  apply IU823FO.D.allN
  let j := Num.norm (V.last A.up)
  exact (j.lt dn.up.up).imp ((j.v.mem ((dx.rd di).up.up)).iff (j.v.mem (V.last A).up))

theorem allowed_spec (P z D x i y : M.obj) (n : N M) :
    M.mem y (allowedOn P z D x i n) ↔
      M.mem y (IU311Internal.Cantor M) ∧ ordinary P z D y ∧ IU311Internal.Near M n (read M x i) y := by
  unfold allowedOn
  apply IU311Internal.mem_cut
  apply IU823FO.D.and (ordinary_code (V.const P) (V.const z) (V.const D) (V.root M))
  unfold IU311Internal.Near
  apply IU823FO.D.allN
  let j := Num.norm (V.last (base M))
  exact (j.lt (Num.const n)).imp ((j.v.mem (V.const (read M x i))).iff (j.v.mem (V.root M).up))

/-- Actual finite cylinder capture using only nonreserved bottom records.
    Works for finite marked slots with holes, not only initial lists. -/
theorem fill_ordinary {P K z D a x forbid : M.obj} (raw : IU311Internal.Raw M P K)
    (small : IU311Internal.Small M a) (arr : IU311Internal.ArrayOn M a x)
    (width : N M) (finite : IU311Internal.Small M forbid) :
    ∃ f, IU311Internal.ArrayOn M a f ∧ IU311Internal.Injects M a f ∧
      (∀ i, M.mem i a → ordinary P z D (read M f i) ∧ ¬ M.mem (read M f i) forbid) ∧
      IU311Internal.cylinder M a width x f := by
  obtain ⟨domains,_,e⟩ := IU311Internal.map_exists a
    (allowed_code (V.const P) (V.const z) (V.const D) (V.const x) (V.root M) (Num.const width))
  have can (i) (hi : M.mem i a) (s) (sf : IU311Internal.Small M s) :
      ∃ y, M.mem y (read M domains i) ∧ ¬ M.mem y s := by
    obtain ⟨y,o,near,h⟩ := fresh_ordinary (z:=z) (D:=D) raw (arr.2 i hi) width sf
    have yc : M.mem y (IU311Internal.Cantor M) := by
      obtain ⟨m,n,w,_,_,_,rfl⟩ := o
      exact payload_real raw m n w
    exact ⟨y,(e _ hi).symm ▸ (allowed_spec _ _ _ _ _ _ _).mpr ⟨yc,o,near⟩,h⟩
  obtain ⟨f,fg,fi,cover⟩ := IU311Internal.finite_packing small finite can
  have cut (i) (hi : M.mem i a) :=
    (allowed_spec P z D x i (read M f i) width).mp (e _ hi ▸ (cover _ hi).1)
  exact ⟨f,⟨fg,fun i hi => (cut i hi).1⟩,fi,fun i hi => ⟨(cut i hi).2.1,(cover i hi).2⟩,
    fun i hi => (cut i hi).2.2⟩

structure RecordMark (P z D domain a x : M.obj) : Prop where
  small : IU311Internal.Small M a
  sub : M.sub a domain
  array : IU311Internal.ArrayOn M a x
  inj : IU311Internal.Injects M a x
  names : ∀ i, M.mem i a → PrintedRecord P z D (read M x i)

/-- Any finite actual injective bottom mark extends to a witnessed
    cylinder in the next real dense-open tail test. All new names are
    nonempty records, so empty-word pairs remain available. -/
theorem extend_one_test {P K z D domain Q a x : M.obj}
    (raw : IU311Internal.Raw M P K)
    (good : IU311Internal.RawGoodSections M domain Q P)
    (mark : RecordMark P z D domain a x) (j : N M) :
    ∃ c y, RecordMark P z D domain c y ∧ M.sub a c ∧ M.sub x y ∧
      (∀ i, M.mem i c → ¬ M.mem i a → ordinary P z D (read M y i)) ∧
      (∀ v, IU311Internal.Fits M domain y v → M.mem v (read M Q j.v)) := by
  let b := IU311Internal.finiteComplement M domain a
  let U := IU311Internal.tailSet M domain a b x (read M Q j.v)
  have sp : IU311Internal.Split M domain a b := IU311Internal.complement_splits mark.sub
  have opden : IU311Internal.OpenRel M b M.empty U ∧ IU311Internal.DenseRel M b M.empty U :=
    good _ _ mark.small mark.sub mark.array (fun i hi => printed_pool (mark.names i hi)) mark.inj j
  obtain ⟨init,hi⟩ := IU311Internal.blank_array b
  obtain ⟨p,hp,_,inU⟩ := opden.2 _ hi _ (IU311Internal.small_empty M) (IU311Internal.empty_sub _) 0
  obtain ⟨e,he,eb,w,forces⟩ := opden.1 p hp inU
  obtain ⟨f,fa,fin,fills,near⟩ := fill_ordinary (z:=z) (D:=D) raw he
    (IU311Internal.restrict_array eb hp.1) w (IU311Internal.finite_values mark.small mark.array)
  have dis (i) (ia : M.mem i a) : ¬ M.mem i e := fun ie => sp.2 _ ia (eb i ie)
  obtain ⟨g,gm,ga⟩ := IU311Internal.plus_array mark.array fa dis
  let c := IU311Internal.plusSet M a e
  let y := IU311Internal.plusSet M x f
  have sub : M.sub c domain := fun i ic => ((IU311Internal.plus_mem _ _ _ _).mp ic).elim
    (mark.sub _) (fun ie => sp.right _ (eb _ ie))
  have inj : IU311Internal.Injects M c y := by
    intro i k ic kc eq
    rcases (IU311Internal.plus_mem _ _ _ _).mp ic with ia|ie <;>
      rcases (IU311Internal.plus_mem _ _ _ _).mp kc with ka|ke
    · exact mark.inj _ _ ia ka ((gm _ ia).symm.trans (eq.trans (gm _ ka)))
    · exact ((fills _ ke).2 (((gm _ ia).symm.trans (eq.trans (ga _ ke))) ▸
        IU311Internal.values_array mark.array _ ia)).elim
    · exact ((fills _ ie).2 (((gm _ ka).symm.trans (eq.symm.trans (ga _ ie))) ▸
        IU311Internal.values_array mark.array _ ka)).elim
    · exact fin _ _ ie ke ((ga _ ie).symm.trans (eq.trans (ga _ ke)))
  have names (i) (ic : M.mem i c) : PrintedRecord P z D (read M y i) := by
    rcases (IU311Internal.plus_mem _ _ _ _).mp ic with ia|ie
    · exact (gm _ ia).symm ▸ mark.names _ ia
    · exact (ga _ ie).symm ▸ ordinary_record (fills _ ie).1
  refine ⟨c,y,⟨mark.small.union he,sub,g,inj,names⟩,
    fun i hi => (IU311Internal.plus_mem _ _ _ _).mpr (.inl hi),
    fun t ht => (IU311Internal.plus_mem _ _ _ _).mpr (.inl ht),fun i ic ni => ?_,
      fun v hv => ?_⟩
  · have ie := ((IU311Internal.plus_mem _ _ _ _).mp ic).resolve_left ni
    exact (ga _ ie).symm ▸ (fills _ ie).1
  · let tail := IU311Internal.fixSlots M b v
    have ta := IU311Internal.restrict_array sp.right hv.1
    have fitX : IU311Internal.Fits M domain x v :=
      ⟨hv.1,fun s hs => hv.2 s ((IU311Internal.plus_mem _ _ _ _).mpr (.inl hs))⟩
    suffices eU : M.mem tail U by
      have h := (IU311Internal.tail_iff ta _ _ _ _).mp eU
      rwa [IU311Internal.glue_rebuild sp mark.array fitX] at h
    apply forces tail ⟨ta,IU311Internal.empty_sub _⟩
    intro i ie q hq
    have atP := IU311Internal.read_fixed e p i ie
    have atTail := IU311Internal.read_fixed b v i (eb i ie)
    have atY : read M v i = read M y i :=
      IU311Internal.read_on hv.1.1 (hv.2 _ ((g.1 _).mpr ⟨i,(IU311Internal.plus_mem _ _ _ _).mpr (.inr ie),rfl⟩))
    have h := near i ie q hq
    rw [atP] at h
    rwa [atTail,atY,ga _ ie]

end IU4101BottomExtension
