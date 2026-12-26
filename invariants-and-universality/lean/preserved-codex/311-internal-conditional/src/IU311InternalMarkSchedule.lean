import IU311InternalMarkInsert

open IU16410 IU823FO
noncomputable section
namespace IU311Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2100000
set_option maxRecDepth 7500

theorem seen_of_color {n t' c v : M.obj} (ne : c ≠ M.empty) (h : Col M n t' v c) :
    Seen M n t' v := by
  have e : ∃ i, M.mem i c := by
    apply Classical.byContradiction
    exact fun h => ne (M.ext _ _ fun i =>
      ⟨fun e => (h ⟨i,e⟩).elim,fun e => (M.empty_spec _ e).elim⟩)
  obtain ⟨i,hi⟩ := e
  exact ⟨i,(h i).mp hi⟩

def StageCoverage (M : Model.{u}) (d h n t' E G : M.obj) (j : N M) (a x : M.obj) :=
  (∀ i, M.mem i d → read M h i = j.v → M.mem i a) ∧
  (Seen M n t' (read M E j.v) → M.mem (read M E j.v) (Values M x)) ∧
  ∀ y, Fits M d x y → M.mem y (read M G j.v)

theorem dStageCoverage {Γ : Type u} {A : Ctx M Γ} {d h n t' E G : M.obj}
    {j : Γ → N M} {a' x' : Γ → M.obj} (hj : Num A j) (ha : V A a') (hx : V A x') :
    D A (fun t => StageCoverage M d h n t' E G (j t) (a' t) (x' t)) := by
  unfold StageCoverage
  apply D.and
  · apply D.all
    exact ((V.last A).mem (V.const _)).imp
      ((((V.const h).rd (V.last A)).eq hj.v.up).imp ((V.last A).mem ha.up))
  apply D.and
  · let val := (V.const E).rd hj.v
    have hSee : D A (fun s => Seen M n t' (read M E (j s).v)) := by
      unfold Seen
      exact .ex (((V.last A).mem (V.const _)).and (val.up.mem ((V.const t').rd (V.last A))))
    apply D.imp hSee
    unfold Values
    apply V.mem val
    apply vCut (V.const _)
    unfold Sets.atPair
    apply D.ex
    exact (((V.last A.up).ord (V.last A).up).mem hx.up.up)
  apply D.all
  exact (dFits (V.const d) hx.up (V.last A)).imp
    ((V.last A).mem ((V.const G).rd hj.v.up))

def ScheduleEdge (M : Model.{u}) (d h n t' layout E G : M.obj) (j old new : N M) :=
  let a := markDomain M d h old
  let x := markGraph M d h E old
  let b := markDomain M d h new
  let y := markGraph M d h E new
  ColoredMark M d n t' layout b y ∧ M.sub a b ∧ M.sub x y ∧ StageCoverage M d h n t' E G j b y

theorem dScheduleEdge {Γ : Type u} {A : Ctx M Γ} {d h n t' layout E G : M.obj}
    {j old new : Γ → N M} (hj : Num A j) (ho : Num A old) (hn : Num A new) :
    D A (fun s => ScheduleEdge M d h n t' layout E G (j s) (old s) (new s)) := by
  let a := vMarkDomain (d:=d) (f:=h) ho
  let x := vMarkGraph (d:=d) (f:=h) (E:=E) ho
  let b := vMarkDomain (d:=d) (f:=h) hn
  let y := vMarkGraph (d:=d) (f:=h) (E:=E) hn
  exact (dColoredMark (V.const d) (V.const n) (V.const t') (V.const layout) b y).and
    ((dSub a b).and ((dSub x y).and (dStageCoverage hj b y)))

def scheduleStep (M : Model.{u}) (d h n t' layout E G : M.obj) (j old : N M) :=
  IU622F.least (ScheduleEdge M d h n t' layout E G j old)

theorem scheduleStep_def {d h n t' layout E G : M.obj} :
    Step (scheduleStep M d h n t' layout E G) := by
  intro Γ A j w hj hw
  exact IU622F.numLeast (dScheduleEdge hj.up hw.up (Num.norm (V.last A)))

def schedule (M : Model.{u}) (d h n t' layout E G : M.obj) (j : N M) :=
  iter (cp 0 0) (scheduleStep M d h n t' layout E G) j

theorem schedule_num {Γ : Type u} {A : Ctx M Γ} {d h n t' layout E G : M.obj}
    {j : Γ → N M} (hj : Num A j) :
    Num A (fun s => schedule M d h n t' layout E G (j s)) :=
  Num.iter (Num.const _) hj (scheduleStep_def (Num.norm (V.last A)).up (Num.norm (V.last A.up)))

theorem zero_domain (d h : M.obj) : markDomain M d h (cp 0 0) = M.empty := by
  apply M.ext
  intro i
  rw [mem_markDomain,lo_cp]
  exact ⟨fun ⟨_,k,hk,_⟩ => (lt0 k hk).elim,fun h => (M.empty_spec _ h).elim⟩

theorem zero_graph (d h E : M.obj) : markGraph M d h E (cp 0 0) = M.empty := by
  have arr := (markGraph_spec (d:=d) (f:=h) (E:=E) (cp 0 0)).1
  rw [zero_domain] at arr
  exact On.ext arr (empty_colored M.empty M.empty M.empty M.empty).array.1
    (fun i hi => (M.empty_spec i hi).elim)

theorem stage_growth {d h n t layout E G P K a x : M.obj}
    (raw : Raw M P K) (ht : Vector M n t)
    (occ : Occupied M n t d layout) (rich : Rich M d layout)
    (covers : ∀ c, Shape M n t c → c ≠ M.empty → ∃ i, M.mem i d ∧ read M layout i = c)
    (good : RawGoodSections M d G P) (fi : Injects M d h)
    (mark : ColoredMark M d n (act M (build M (rawBank M P)) n t) layout a x)
    (j : N M) :
    ∃ b y, ColoredMark M d n (act M (build M (rawBank M P)) n t) layout b y ∧
      M.sub a b ∧ M.sub x y ∧ StageCoverage M d h n (act M (build M (rawBank M P)) n t) E G j b y := by
  let g := rawBank M P
  let t' := act M (build M g) n t
  have hg : Bank M g := (rawSupply raw).1
  have assign : ∃ a' x', ColoredMark M d n t' layout a' x' ∧ M.sub a a' ∧ M.sub x x' ∧
      (∀ i, M.mem i d → read M h i = j.v → M.mem i a') := by
    by_cases e : ∃ i, M.mem i d ∧ read M h i = j.v
    · obtain ⟨i,id',match'⟩ := e
      obtain ⟨b,y,hm,sub1,sub2,hit⟩ := fill_required_slot hg ht occ mark id'
      exact ⟨b,y,hm,sub1,sub2,fun k kd ek => (fi _ _ id' kd (match'.trans ek.symm)) ▸ hit⟩
    · exact ⟨a,x,mark,fun _ h => h,fun _ h => h,fun i id' et => (e ⟨i,id',et⟩).elim⟩
  obtain ⟨b,y,hm,ab,xy,bslot⟩ := assign
  let v := read M E j.v
  have place : ∃ b' y', ColoredMark M d n t' layout b' y' ∧ M.sub b b' ∧ M.sub y y' ∧
      (Seen M n t' v → M.mem v (Values M y')) := by
    by_cases hv : Seen M n t' v
    · obtain ⟨c,z,hm',bc,yz,hv'⟩ := place_required_value hg ht rich covers hm hv
      exact ⟨c,z,hm',bc,yz,fun _ => hv'⟩
    · exact ⟨b,y,hm,fun _ h => h,fun _ h => h,fun h => (hv h).elim⟩
  obtain ⟨c,z,hm',bc,yz,cvalue⟩ := place
  obtain ⟨o,p,hf,co,zp,inside⟩ := finite_test_extension raw ht occ good hm' j
  exact ⟨o,p,hf,fun _ h => co _ (bc _ (ab _ h)),fun _ h => zp _ (yz _ (xy _ h)),
    fun i hi eq => co _ (bc _ (bslot _ hi eq)),
    fun h => subset_values zp _ (cvalue h),inside⟩

theorem actual_step_admits {d h n t layout E G P K : M.obj}
    (raw : Raw M P K) (ht : Vector M n t)
    (occ : Occupied M n t d layout) (rich : Rich M d layout)
    (covers : ∀ c, Shape M n t c → c ≠ M.empty → ∃ i, M.mem i d ∧ read M layout i = c)
    (good : RawGoodSections M d G P) (fi : Injects M d h)
    (fn' : ∀ i, M.mem i d → M.mem (read M h i) M.omega)
    (enum : ∀ v, Seen M n (act M (build M (rawBank M P)) n t) v → ∃ k : N M, read M E k.v = v)
    (j w : N M)
    (mark : ColoredMark M d n (act M (build M (rawBank M P)) n t) layout
      (markDomain M d h w) (markGraph M d h E w)) :
    ScheduleEdge M d h n (act M (build M (rawBank M P)) n t) layout E G j w
      (scheduleStep M d h n (act M (build M (rawBank M P)) n t) layout E G j w) := by
  obtain ⟨b,y,h,ab,xy,hits⟩ := stage_growth raw ht occ rich covers good fi mark (E:=E) j
  have enumeration (i) (hi : M.mem i b) : ∃ k : N M, read M E k.v = read M y i :=
    enum _ (seen_of_color (occ _ (h.slots _ hi)).2 (h.color _ hi))
  obtain ⟨v,dom,graph⟩ := encode_finite_mark fi fn' h.small h.slots h.array enumeration
  apply (IU622F.least_spec (dScheduleEdge (Num.const j) (Num.const w) (Num.norm (V.root M)))
    ⟨v,?_⟩).1
  unfold ScheduleEdge
  dsimp only
  rw [dom,graph]
  exact ⟨h,ab,xy,hits⟩

end IU311Internal

#print axioms IU311Internal.stage_growth
#print axioms IU311Internal.actual_step_admits
