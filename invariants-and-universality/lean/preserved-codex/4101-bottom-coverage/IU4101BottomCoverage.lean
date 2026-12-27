import IU4101BottomExtension
import IU4101AnchoredBoard

open IU16410 IU823FO IU4101ADRecoding IU4101BottomWords IU4101BottomRecords IU4101BottomExtension Classical
noncomputable section
namespace IU4101BottomCoverage
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 10000000
set_option maxRecDepth 8500
local instance instModelMem (M : Model.{u}) : Membership M.obj M.obj := membership M

theorem empty_mark (P z D domain : M.obj) : RecordMark P z D domain M.empty M.empty := by
  have oe : IU311Internal.On M M.empty M.empty := by
    intro p
    exact ⟨fun h => (M.empty_spec p h).elim,fun ⟨i,h,_⟩ => (M.empty_spec i h).elim⟩
  exact ⟨IU311Internal.small_empty M,IU311Internal.empty_sub _,⟨oe,fun i h => (M.empty_spec i h).elim⟩,
    fun i _ hi => (M.empty_spec i hi).elim,fun i hi => (M.empty_spec i hi).elim⟩

theorem plus_mark {P z D domain a x : M.obj} {i : M.obj} {r : Real M}
    (mark : RecordMark P z D domain a x)
    (is : M.mem i domain) (ia : ¬ M.mem i a)
    (fresh : ¬ M.mem r.v (IU311Internal.Values M x))
    (name : PrintedRecord P z D r.v) :
    ∃ c y, RecordMark P z D domain c y ∧ M.sub a c ∧ M.sub x y ∧
      M.mem i c ∧ read M y i = r.v := by
  let p := IU311Internal.oneBoard M i r
  let b := M.singleton i
  have ap := (IU311Internal.oneBoard_valid i r).1
  have dis (k) (ka : M.mem k a) : ¬ M.mem k b := fun kb =>
    ia (((IU311Internal.singleton_iff_value _ _ _).mp kb) ▸ ka)
  obtain ⟨aplus,left,right⟩ := IU311Internal.plus_array mark.array ap dis
  let y := IU311Internal.plusSet M x p
  let c := IU311Internal.plusSet M a b
  have zc : M.mem i c := (IU311Internal.plus_mem _ _ _ _).mpr
    (.inr ((IU311Internal.singleton_iff_value _ _ _).mpr rfl))
  have ib : M.mem i b := (IU311Internal.singleton_iff_value _ _ _).mpr rfl
  have eq : read M y i = r.v :=
    (right _ ib).trans (IU311Internal.singleton_read i r)
  refine ⟨c,y,⟨mark.small.union (IU311Internal.small_one _),?_,aplus,?_,?_⟩,
    fun k hk => (IU311Internal.plus_mem _ _ _ _).mpr (.inl hk),
    fun p hp => (IU311Internal.plus_mem _ _ _ _).mpr (.inl hp),zc,eq⟩
  · intro j hj
    rcases (IU311Internal.plus_mem _ _ _ _).mp hj with h|h
    · exact mark.sub j h
    · exact ((IU311Internal.singleton_iff_value _ _ _).mp h).symm ▸ is
  · intro j k jc kc e
    rcases (IU311Internal.plus_mem _ _ _ _).mp jc with h|h <;>
      rcases (IU311Internal.plus_mem _ _ _ _).mp kc with g|g
    · exact mark.inj _ _ h g ((left _ h).symm.trans (e.trans (left _ g)))
    · have he := (IU311Internal.singleton_iff_value _ _ _).mp g
      subst k
      exact (fresh (((left _ h).symm.trans (e.trans eq)) ▸ IU311Internal.values_array mark.array _ h)).elim
    · have he := (IU311Internal.singleton_iff_value _ _ _).mp h
      subst j
      exact (fresh (((left _ g).symm.trans (e.symm.trans eq)) ▸ IU311Internal.values_array mark.array _ g)).elim
    · exact ((IU311Internal.singleton_iff_value _ _ _).mp h).trans
        ((IU311Internal.singleton_iff_value _ _ _).mp g).symm
  · intro j hj
    rcases (IU311Internal.plus_mem _ _ _ _).mp hj with h|h
    · exact (left _ h).symm ▸ mark.names _ h
    · have he := (IU311Internal.singleton_iff_value _ _ _).mp h
      subst j
      exact eq.symm ▸ name

theorem covers_old_slot {a c x y i : M.obj} (ac : M.sub a c) (xy : M.sub x y)
    (h : IU311Internal.ArrayOn M a x) (k : IU311Internal.ArrayOn M c y)
    (hi : M.mem i a) :
    M.mem i c ∧ read M y i = read M x i :=
  ⟨ac _ hi,IU311Internal.read_on k.1 (xy _ ((h.1 _).mpr ⟨i,hi,rfl⟩))⟩

theorem covers_old_value {x y r : M.obj} (xy : M.sub x y)
    (hr : M.mem r (IU311Internal.Values M x)) : M.mem r (IU311Internal.Values M y) := by
  obtain ⟨real,i,occ⟩ := (IU311Internal.mem_values _ _).mp hr
  exact (IU311Internal.mem_values _ _).mpr ⟨real,i,xy _ occ⟩

theorem cover_slot {P K z D domain a x i : M.obj} (raw : IU311Internal.Raw M P K)
    (mark : RecordMark P z D domain a x) (is : M.mem i domain) :
    ∃ c y, RecordMark P z D domain c y ∧ M.sub a c ∧ M.sub x y ∧ M.mem i c := by
  by_cases inA : M.mem i a
  · exact ⟨a,x,mark,fun _ h => h,fun _ h => h,inA⟩
  · have real : M.mem M.empty (IU311Internal.Cantor M) :=
      (M.power_spec _ _).mpr (IU311Internal.empty_sub _)
    obtain ⟨r,name,_,fresh⟩ := fresh_ordinary (z:=z) (D:=D) raw real 0
      (IU311Internal.finite_values mark.small mark.array)
    obtain ⟨m,n,w,nonempty,word,letters,e⟩ := name
    subst r
    obtain ⟨R,rr⟩ := (IU311Internal.real_iff _ _).mp (payload_real raw m n w)
    have freshR (h : M.mem R.v (IU311Internal.Values M x)) : False := fresh (rr.symm ▸ h)
    have rname : PrintedRecord P z D R.v :=
      ⟨m,n,w,word,letters,rr.symm⟩
    obtain ⟨c,y,mark,ac,xy,ic,_⟩ := plus_mark mark is inA freshR rname
    exact ⟨c,y,mark,ac,xy,ic⟩

theorem positive_slot (i : N M) :
    M.mem (S i).v (IU4101AnchoredBoard.tailDomain M) := by
  apply (IU311Internal.mem_finiteComplement _ _).mpr
  exact ⟨(S i).ok,fun h => sn i (N.ext ((IU311Internal.singleton_iff_value _ _ _).mp h))⟩

theorem cover_record {P K z D a x r : M.obj} (raw : IU311Internal.Raw M P K)
    (mark : RecordMark P z D (IU4101AnchoredBoard.tailDomain M) a x)
    (req : PrintedRecord P z D r) :
    ∃ c y, RecordMark P z D (IU4101AnchoredBoard.tailDomain M) c y ∧
      M.sub a c ∧ M.sub x y ∧ M.mem r (IU311Internal.Values M y) := by
  by_cases inR : M.mem r (IU311Internal.Values M x)
  · exact ⟨a,x,mark,fun _ h => h,fun _ h => h,inR⟩
  · obtain ⟨_,avoid⟩ := mark.small.bound (fun i => (S i).v)
      ((Num.norm (V.root M)).s.v) (fun _ _ e => injS (N.ext e))
    have rreal : M.mem r (IU311Internal.Cantor M) := by
      obtain ⟨m,n,w,_,_,rfl⟩ := req
      exact payload_real raw m n w
    obtain ⟨R,rr⟩ := (IU311Internal.real_iff _ _).mp rreal
    have rname : PrintedRecord P z D R.v := rr ▸ req
    have rn : ¬ M.mem R.v (IU311Internal.Values M x) := fun h => inR (rr.symm ▸ h)
    obtain ⟨c,y,m,ac,xy,is,v⟩ := plus_mark mark (positive_slot _) (avoid _ (refl _)) rn rname
    exact ⟨c,y,m,ac,xy,rr.symm ▸ (v ▸ IU311Internal.values_array m.array _ is)⟩

/-- A single real back-and-forth step in positive physical bottom slots:
    cover the given standard slot and a specified actual record, and
    force the next test, without changing any older marks. -/
theorem actual_bottom_step {P K z D Q a x r : M.obj}
    (raw : IU311Internal.Raw M P K)
    (good : IU311Internal.RawGoodSections M (IU4101AnchoredBoard.tailDomain M) Q P)
    (mark : RecordMark P z D (IU4101AnchoredBoard.tailDomain M) a x)
    (req : PrintedRecord P z D r) (i j : N M) :
    ∃ c y, RecordMark P z D (IU4101AnchoredBoard.tailDomain M) c y ∧
      M.sub a c ∧ M.sub x y ∧ M.mem (S i).v c ∧ M.mem r (IU311Internal.Values M y) ∧
      (∀ v, IU311Internal.Fits M (IU4101AnchoredBoard.tailDomain M) y v → M.mem v (read M Q j.v)) := by
  obtain ⟨b,u,markU,ab,xu,slot⟩ := cover_slot raw mark (positive_slot i)
  obtain ⟨c,y,markY,bc,uy,range⟩ := cover_record raw markU req
  obtain ⟨d,v,markV,cd,yv,_,force⟩ := extend_one_test raw good markY j
  exact ⟨d,v,markV,fun k hk => cd _ (bc _ (ab _ hk)),
    fun k hk => yv _ (uy _ (xu _ hk)),
    cd _ (bc _ slot),covers_old_value yv range,force⟩

end IU4101BottomCoverage
