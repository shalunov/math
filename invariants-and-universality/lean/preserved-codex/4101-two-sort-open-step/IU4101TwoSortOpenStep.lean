import IU4101RectangleGuard

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology IU4101FiniteBasis
open IU4101SignedBasis IU4101BottomBoard IU4101TwoSortStage IU4101RectangleRows IU4101RectangleGuard
open IU4101TwoSortPhysical IU4101LookupPoolAlignment IU4101DualSuccessorPlacement
open IU4101FirstSuccessorRestriction IU4101FirstSuccessorRecords IU4101BottomRecords
open IU4101BottomWords IU4102.Native Classical
noncomputable section
namespace IU4101TwoSortOpenStep
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 20000000
set_option maxRecDepth 9500
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M

def positiveSlots (n : N M) :=
  IU311Internal.cut M (S n).v (fun i => i ≠ (0 : N M).v)

theorem slots_iff (n : N M) (i : M.obj) :
    M.mem i (positiveSlots n) ↔ ∃ j : N M, j < n ∧ i = (S j).v := by
  unfold positiveSlots
  rw [IU311Internal.mem_cut _ ((V.root M).eq (V.const (0 : N M).v)).neg]
  constructor
  · rintro ⟨is,nonzero⟩
    let k : N M := ⟨i,IU311Internal.bounded_nat (S n) i is⟩
    have nn : k ≠ 0 := fun h => nonzero (congrArg N.v h)
    obtain ⟨j,eq⟩ := (casesN k).resolve_left nn
    have h : S j < S n := eq ▸ (show k < S n from is)
    have h' : j < n := by
      have h'' := ltS.mp h
      rcases h'' with e|e
      · exact e ▸ next j
      · exact IU823FO.trans (next j) e
    exact ⟨j,h',congrArg N.v eq⟩
  · rintro ⟨j,jh,rfl⟩
    have ss : S j < S n := by
      obtain ⟨k,kj⟩ := (casesN n).resolve_left (fun e => lt0 j (e ▸ jh))
      have q : S j ≤ n := kj.symm ▸ monoS (ltS.mp (kj ▸ jh))
      exact ltS.mpr q
    exact ⟨ss,fun h => sn j (N.ext h)⟩

theorem slots_small (n : N M) : IU311Internal.Small M (positiveSlots n) :=
  (IU311Internal.small_nat (S n)).subset (fun i ih =>
    ((IU311Internal.mem_cut _ ((V.root M).eq (V.const (0 : N M).v)).neg i).mp ih).1)

theorem slots_sub (n : N M) : M.sub (positiveSlots n) M.omega := by
  intro i h
  obtain ⟨j,_,rfl⟩ := (slots_iff n i).mp h
  exact (S j).ok

theorem zero_not_slots (n : N M) : ¬ M.mem (0 : N M).v (positiveSlots n) := by
  intro h
  obtain ⟨j,_,e⟩ := (slots_iff n _).mp h
  exact sn j (N.ext e.symm)

structure Exact (p z s x q : M.obj) (rank : N M) (table : Real M) (L U : N M) : Prop where
  lower_diff : ∀ j k : N M, j < lo L → k < lo L → j ≠ k →
    outputAt p z x (look L j) ≠ outputAt p z x (look L k)
  upper_diff : ∀ j k : N M, j < lo U → k < lo U → j ≠ k →
    packedRecord z s x (look U j) ≠ packedRecord z s x (look U k)
  upper_valid : ∀ j : N M, j < lo U → Valid z s x (look U j)
  lower_read : ∀ j : N M, j < lo L →
    read M (lowerOf z q) j.v = outputAt p z x (look L j)
  edge : ∀ (j k : N M), j < lo U → k < lo L →
    bit table (edgeIndex z s x rank (look L k) (look U j)) = requestBit (read M q s) j k

theorem Exact.matches {p z s x q : M.obj} {rank L U : N M} {table : Real M}
    (e : Exact p z s x q rank table L U) (width : N M) :
    Matches p z s x (lowerOf z q) (read M q s) rank width table L U :=
  ⟨e.lower_diff,e.upper_diff,e.upper_valid,
    fun j h k _ => by rw [e.lower_read j h],e.edge⟩

private theorem request_from_bit (A : M.obj) (j k : N M) (t : Real M) (i : N M)
    (h : requestBit A j k = 1 ↔ bit t i = 1) : requestBit A j k = bit t i := by
  unfold requestBit bit at *
  by_cases a : M.mem k.v (read M A j.v) <;> by_cases b : M.mem i.v t.v
  · simp [a,b]
  · simp [a,b,(nz (M:=M)).symm] at h
  · simp [a,b,(nz (M:=M)).symm] at h
  · simp [a,b]

theorem exact_from_render (P : RawPlan M) {z s p K x q : M.obj} {rank width L U : N M}
    {table : Real M} (raw : IU311Internal.Raw M p K)
    (za : M.mem z P.a) (sa : M.mem s P.a) (zv : IU4102.void z) (one : IU4102.succ z s)
    (qX : M.mem q P.X)
    (m : Matches p z s x (lowerOf z q) (read M q s) rank width table L U) :
    let y := render P.a z s p x q rank table (frontier L) (frontier U)
    M.mem y P.X ∧ Exact p z s x y rank table L U := by
  let y := render P.a z s p x q rank table (frontier L) (frontier U)
  obtain ⟨yX,bb,sb,_⟩ := render_actual rank table (frontier_inside L) (frontier_inside U) raw za sa zv one qX
  change M.mem y P.X at yX
  refine ⟨yX,⟨m.lower_diff,m.upper_diff,m.upper_valid,fun j _ => ?_,fun j k _ _ => ?_⟩⟩
  · rw [lower_of_read]
    exact bb j
  · symm
    apply request_from_bit
    exact (rankone_test P sa one yX j k (0 : N M).v).symm.trans (sb j k)

private theorem base_board (P : RawPlan M) {B z q G c : M.obj} (za : M.mem z P.a)
    (zv : IU4102.void z) (chart : Chart P.X B G c) (qx : M.mem q P.X) :
    ∃ b, goodBoard G b ∧ physicalBoard P.a z c b = q ∧
      ∀ j : N M, read M b (S j).v = read M (lowerOf z q) j.v := by
  obtain ⟨r,v⟩ := IU4103.total chart.graph qx
  have rr := chart.real r (IU4103.typed chart.graph v).2
  have base := IU4101ZeroPrefix.physical_zero_roster za zv qx
  obtain ⟨g,h⟩ := physical_board_assemble P.H chart v rr base
  refine ⟨assembleBoard r (read M q z),g,h.trans (patch_id P.H ((P.raw q).mp qx)),fun j => ?_⟩
  rw [assembled_succ _ _ rr,lower_of_read]

private theorem physical_lower_read {a z b G c : M.obj}
    (za : M.mem z a) (g : goodBoard G b) (j : N M) :
    read M (lowerOf z (physicalBoard a z c b)) j.v = read M b (S j).v := by
  rw [lower_of_read,physicalBoard,patch_read_same za,
    read_old (bottom_roster_actual b).1 ((bottom_roster_actual b).2 j)]
  unfold bottomDatum
  rw [IU4101ZeroPrefix.encode_bottom_datum]
  exact congrArg Real.v (view_eq ⟨read M b (S j).v,(M.power_spec _ _).mp (g.1.2 _ (S j).ok)⟩)

/-- One complete dense Core step on the actual designated two physical
    sorts. Both old assigned frontiers survive exactly; an entirely
    actual output prototype, extended exact matching, and a signed
    certificate force both the old raw neighborhood and the new test. -/
theorem next_open_step (P : RawPlan M) {C B z s G c D U Q p K x q : M.obj}
    (basis : Refined P C B) (za : M.mem z P.a) (sa : M.mem s P.a)
    (zv : IU4102.void z) (one : IU4102.succ z s)
    (chart : Chart P.X B G c) (dense : DenseChart G)
    (bank : RowBank P B z G c D U Q)
    (sections : IU311Internal.RawGoodSections M M.omega Q (Aligned p))
    (raw : IU311Internal.Raw M p K) (qX : M.mem q P.X)
    (rank w j : N M) (table : Real M) (upper : UpperArm table) (lower : LowerArm table)
    {L T : N M} (old : Exact (Aligned p) z s x q rank table L T)
    (qw : IU4102.row B w.v q) :
    ∃ l u h : N M, ∃ y, Initial L l ∧ Initial T u ∧ M.mem y P.X ∧
      Exact (Aligned p) z s x y rank table l u ∧
      IU4102.row B h.v y ∧
      (∀ r, IU4102.row B h.v r → IU4102.row B w.v r ∧ M.mem r (read M U j.v)) := by
  obtain ⟨b,bG,phys,bread⟩ := base_board P za zv chart qX
  let a := positiveSlots (lo L)
  let f := IU311Internal.fixSlots M a b
  have rd (i : M.obj) (ih : M.mem i a) : read M f i = read M b i :=
    IU311Internal.read_fixed a b i ih
  have ar : IU311Internal.ArrayOn M a f := by
    have t := IU311Internal.tab_spec a ((V.const b).rd (V.root M))
    exact ⟨t.1,fun i h => (rd i h).symm ▸ bG.1.2 i (slots_sub _ i h)⟩
  have pinned (n : N M) (h : n < lo L) : read M f (S n).v =
      outputAt (Aligned p) z x (look L n) := by
    have n' := (slots_iff (lo L) (S n).v).mpr ⟨n,h,rfl⟩
    rw [rd _ n',bread,old.lower_read n h]
  have inj : IU311Internal.Injects M a f := by
    intro i j ih jh e
    obtain ⟨r,rl,rfl⟩ := (slots_iff (lo L) i).mp ih
    obtain ⟨s,sl,rfl⟩ := (slots_iff (lo L) j).mp jh
    exact congrArg (fun n : N M => (S n).v) (Classical.byContradiction (fun h =>
      old.lower_diff r s rl sl h ((pinned r rl).symm.trans (e.trans (pinned s sl)))))
  have values (i : M.obj) (ih : M.mem i a) : IU311Internal.InPool M (Aligned p) (read M f i) := by
    obtain ⟨n,nl,rfl⟩ := (slots_iff (lo L) i).mp ih
    rw [pinned n nl]
    exact payload_in_pool _ _ _ _
  let guard := joinWord w (edgeWord P s (read M q s) (lo T) (lo L))
  have hg : IU4102.row B guard.v q :=
    (append_edge_guard P basis sa one qX w (lo T) (lo L)).mpr ⟨qw,fun _ _ _ _ => rfl⟩
  obtain ⟨b',g',pb,h,hr,cert⟩ :=
    next_pinned_signed_guard P basis za zv chart dense bank sections
      (slots_small (lo L)) (slots_sub (lo L)) (zero_not_slots (lo L)) ar values inj bG
      (fun i ih => (rd i ih).symm) guard j (phys.symm ▸ hg)
  let q' := physicalBoard P.a z c b'
  have q'X : M.mem q' P.X := physical_board_X P.H zv P.raw chart g'
  have guards := (append_edge_guard P basis sa one q'X w (lo T) (lo L)).mp (cert q' hr).1
  have m : Matches (Aligned p) z s x (lowerOf z q') (read M q' s)
      rank (radius P z s h) table L T := by
    refine ⟨old.lower_diff,old.upper_diff,old.upper_valid,?_,fun j k jt kl => ?_⟩
    · intro k kl i il
      have ia := (slots_iff (lo L) (S k).v).mpr ⟨k,kl,rfl⟩
      change (M.mem i.v (read M (lowerOf z (physicalBoard P.a z c b')) k.v) ↔ _)
      rw [physical_lower_read za g',pb _ ia,pinned k kl]
    · exact (old.edge j k jt kl).trans (guards.2 j k jt kl).symm
  obtain ⟨l,u,il,iu,_,_,matched,hw⟩ :=
    finite_row_extension P basis za sa zv one q'X raw h rank table upper lower hr m
  obtain ⟨yX,yExact⟩ := exact_from_render P (aligned_raw raw).1 za sa zv one q'X matched
  exact ⟨l,u,h,_,il,iu,yX,yExact,hw,fun r rH =>
    let a := cert r rH
    ⟨(basis.join w (edgeWord P s (read M q s) (lo T) (lo L)) r).mp a.1 |>.1,a.2⟩⟩

end IU4101TwoSortOpenStep
