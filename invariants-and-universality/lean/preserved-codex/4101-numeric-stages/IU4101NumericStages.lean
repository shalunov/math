import IU4101WitnessedExtension

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101BottomWords IU4101BottomRecords
  IU4101BottomExtension IU4101BottomCoverage IU4101BottomFiniteCode IU4101BottomCertificates
  IU4101WitnessedExtension IU4101AnchoredBoard Classical
noncomputable section
namespace IU4101NumericStages
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 10000000
set_option maxRecDepth 8500
local instance instModelMem (M : Model.{u}) : Membership M.obj M.obj := membership M

def selection (w i : N M) := hi (look w (position w i))

theorem slot_mem {w i : N M} : M.mem i.v (slotSet w) ↔ isSlot w i := by
  rw [slot_set_iff,and_iff_right i.ok,asN_v]

theorem read_slot (P z X : M.obj) {w i : N M} (hi : isSlot w i) :
    read M (markOf P z X w) i.v = outputAt P z X (selection w i) := by
  rw [(mark_of_spec P z X w).2 _ (slot_mem.mpr hi),placed,asN_v]
  rfl

theorem intrinsic_mark {P K z X : M.obj} (raw : IU311Internal.Raw M P K) (w : N M) :
    IU311Internal.ArrayOn M (slotSet w) (markOf P z X w) ∧
      ∀ i, M.mem i (slotSet w) → PrintedRecord P z X (read M (markOf P z X w) i) := by
  have q := mark_of_spec P z X w
  refine ⟨⟨q.1,?_⟩,?_⟩
  · intro i h
    rw [q.2 _ h]
    exact payload_real raw _ _ _
  · intro i h
    rw [q.2 _ h]
    let k := hi (look w (position w (asN M i)))
    exact (output_range P z X _).mp ⟨k,((output_stream_spec P z X).2 k).symm⟩

def LegalSlots (w : N M) := ∀ j : N M, j < lo w → lo (look w j) ≠ 0

def DistinctNames (P z X : M.obj) (w : N M) :=
  ∀ i j : N M, isSlot w i → isSlot w j →
    outputAt P z X (selection w i) = outputAt P z X (selection w j) → i = j

theorem legal_slots_iff (w : N M) : LegalSlots w ↔ M.sub (slotSet w) (tailDomain M) := by
  constructor
  · intro legal i hi
    obtain ⟨iw,j,jl,e⟩ := (slot_set_iff _ _).mp hi
    have r : (lo (look w j)).v = i := (congrArg N.v e).trans
      (congrArg N.v (asN_v (⟨i,iw⟩ : N M)))
    refine (IU311Internal.mem_finiteComplement _ _).mpr ⟨iw,fun h => legal j jl (N.ext ?_)⟩
    exact r.trans ((IU311Internal.singleton_iff_value _ _ _).mp h)
  · intro sub j jl e
    let i := lo (look w j)
    have iw : M.mem i.v (slotSet w) := slot_mem.mpr ⟨j,jl,rfl⟩
    have q : i.v = M.empty := congrArg N.v e
    exact tail_not_zero M (q ▸ sub _ iw)

theorem distinct_names_iff (P z X : M.obj) (w : N M) :
    DistinctNames P z X w ↔ IU311Internal.Injects M (slotSet w) (markOf P z X w) := by
  constructor
  · intro d i j hi hj e
    obtain ⟨inw,ih⟩ := (slot_set_iff _ _).mp hi
    obtain ⟨jnw,jh⟩ := (slot_set_iff _ _).mp hj
    let k : N M := ⟨i,inw⟩
    let l : N M := ⟨j,jnw⟩
    have isk : isSlot w k := (asN_v k) ▸ ih
    have isl : isSlot w l := (asN_v l) ▸ jh
    have eq : read M (markOf P z X w) k.v = read M (markOf P z X w) l.v := e
    rw [read_slot P z X isk,read_slot P z X isl] at eq
    exact congrArg N.v (d k l isk isl eq)
  · intro d i j hi hj e
    apply N.ext (d _ _ (slot_mem.mpr hi) (slot_mem.mpr hj) ?_)
    rwa [read_slot P z X hi,read_slot P z X hj]

theorem record_mark_numeric_iff {P K z X : M.obj} (raw : IU311Internal.Raw M P K) (w : N M) :
    RecordMark P z X (tailDomain M) (slotSet w) (markOf P z X w) ↔
      LegalSlots w ∧ DistinctNames P z X w := by
  have d := distinct_names_iff P z X w
  have s := legal_slots_iff w
  have q := intrinsic_mark (z:=z) (X:=X) raw w
  exact ⟨fun p => ⟨s.mpr p.sub,d.mpr p.inj⟩,
    fun ⟨l,r⟩ => ⟨slot_small w,s.mp l,q.1,d.mp r,q.2⟩⟩

def ExtendsNames (P z X : M.obj) (w v : N M) :=
  ∀ i : N M, isSlot w i → isSlot v i ∧
    outputAt P z X (selection w i) = outputAt P z X (selection v i)

theorem extends_names_iff (P z X : M.obj) (w v : N M) :
    ExtendsNames P z X w v ↔
      M.sub (slotSet w) (slotSet v) ∧ M.sub (markOf P z X w) (markOf P z X v) := by
  constructor
  · intro ext
    have s (i) (iw : M.mem i (slotSet w)) : M.mem i (slotSet v) := by
      obtain ⟨r,l⟩ := (slot_set_iff _ _).mp iw
      exact (slot_set_iff _ _).mpr ⟨r,(ext (asN M i) l).1⟩
    refine ⟨s,fun p hp => ?_⟩
    obtain ⟨i,iw,rfl⟩ := ((mark_of_spec P z X w).1 _).mp hp
    obtain ⟨inw,ii⟩ := (slot_set_iff _ _).mp iw
    let k : N M := ⟨i,inw⟩
    have ks : isSlot w k := (asN_v k) ▸ ii
    have ek := ext k ks
    have e : read M (markOf P z X w) k.v = read M (markOf P z X v) k.v := by
      rw [read_slot P z X ks,read_slot P z X ek.1]
      exact ek.2
    exact ((mark_of_spec P z X v).1 _).mpr ⟨i,s _ iw,congrArg (M.ordered i) e⟩
  · rintro ⟨sub,keep⟩ i h
    have is : M.mem i.v (slotSet w) := slot_mem.mpr h
    have it : isSlot v i := slot_mem.mp (sub _ is)
    refine ⟨it,?_⟩
    have e := IU311Internal.read_on (mark_of_spec P z X v).1
      (keep _ ((mark_of_spec P z X w).1 _ |>.mpr ⟨i.v,is,rfl⟩))
    rw [read_slot P z X h,read_slot P z X it] at e
    exact e.symm

theorem values_on_mark_iff (P z X : M.obj) (w : N M) {r : M.obj}
    (arr : IU311Internal.ArrayOn M (slotSet w) (markOf P z X w)) :
    M.mem r (IU311Internal.Values M (markOf P z X w)) ↔
      ∃ i : N M, isSlot w i ∧ r = outputAt P z X (selection w i) := by
  constructor
  · intro p
    obtain ⟨_,j,jp⟩ := (IU311Internal.mem_values _ _).mp p
    obtain ⟨i,iw,e⟩ := (arr.1 _).mp jp
    have eq : i = j := (op_inj e).1.symm
    subst j
    have ⟨num,is⟩ := (slot_set_iff _ _).mp iw
    let k : N M := ⟨i,num⟩
    have ks : isSlot w k := (asN_v k) ▸ is
    have ex := (op_inj e).2
    change r = read M (markOf P z X w) k.v at ex
    rw [read_slot P z X ks] at ex
    exact ⟨k,ks,ex⟩
  · rintro ⟨i,iw,rfl⟩
    rw [← read_slot P z X iw]
    exact IU311Internal.values_array arr _ (slot_mem.mpr iw)

def NumCaptures (P z X : M.obj) (q v : N M) :=
  ∀ j : N M, j < lo q →
    let i := lo (look q j)
    isSlot v i ∧ Fits (view M (outputAt P z X (selection v i))) (hi (look q j))

theorem num_captures_iff (P z X : M.obj) (q v : N M) :
    NumCaptures P z X q v ↔ captures q (slotSet v) (markOf P z X v) := by
  constructor
  · intro h
    have hh : M.sub (slotSet q) (slotSet v) := by
      intro i hi
      obtain ⟨inn,j,jl,e⟩ := (slot_set_iff _ _).mp hi
      have k := (h j jl).1
      exact (slot_set_iff _ _).mpr ⟨inn,e ▸ k⟩
    refine ⟨hh,fun j jl => ?_⟩
    have hp := h j jl
    rw [read_slot P z X hp.1]
    exact hp.2
  · rintro ⟨sub,allow⟩ j jl
    let i := lo (look q j)
    have h : M.mem i.v (slotSet q) := slot_mem.mpr ⟨j,jl,rfl⟩
    have k : isSlot v i := slot_mem.mp (sub _ h)
    have w := allow j jl
    rw [read_slot P z X k] at w
    exact ⟨k,w⟩

/-- Apart from parameters fixed before seeing the input, the only
    dependencies are explicit named payload equalities and finite
    bit-prefix observations of individual such payloads. -/
def NumericStage (P z X Q : M.obj) (i w v : N M) :=
  LegalSlots v ∧ DistinctNames P z X v ∧ ExtendsNames P z X w v ∧ isSlot v (S i) ∧
    (∃ j : N M, isSlot v j ∧ outputAt P z X i = outputAt P z X (selection v j)) ∧
    ∃ q : N M, M.mem (cp i q).v (witnessBank (tailDomain M) Q) ∧ NumCaptures P z X q v

theorem witnessed_stage_iff_numeric {P K z X Q : M.obj} (raw : IU311Internal.Raw M P K)
    (i w v : N M) :
    WitnessedStage P z X Q i w v ↔ NumericStage P z X Q i w v := by
  have rmark := record_mark_numeric_iff (z:=z) (X:=X) raw v
  have ext := extends_names_iff P z X w v
  have arr := (intrinsic_mark (z:=z) (X:=X) raw v).1
  have val := values_on_mark_iff P z X v (r:=outputAt P z X i) arr
  constructor
  · rintro ⟨r,s,t,y,c,b,cert,cap⟩
    exact ⟨(rmark.mp r).1,(rmark.mp r).2,ext.mpr ⟨s,t⟩,slot_mem.mp y,val.mp c,b,cert,
      (num_captures_iff P z X b v).mpr cap⟩
  · rintro ⟨l,r,s,t,c,b,cert,cap⟩
    have e := ext.mp s
    exact ⟨rmark.mpr ⟨l,r⟩,e.1,e.2,slot_mem.mpr t,val.mpr c,b,cert,
      (num_captures_iff P z X b v).mp cap⟩

end IU4101NumericStages
