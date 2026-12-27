import IU4101SelectedTail
import IU4102DesignatedDiagram

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology
open IU4101BottomBoard IU4101BottomWords IU4101BottomRecords IU4101BottomFiniteCode
open IU4101AnchoredBoard IU4101SelectedTail IU4102.Native Classical
noncomputable section
namespace IU4101ZeroPrefix
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 14000000
set_option maxRecDepth 9000
local instance instModelMem (M : Model.{u}) : Membership M.obj M.obj := membership M

def RosterRange (z D x : M.obj) :=
  ∃ i : N M, x = read M (read M D z) i.v

def SameRoster (z D U : M.obj) :=
  ∀ x, RosterRange z D x ↔ RosterRange z U x

theorem physical_zero_roster {P : RawPlan M} {z D : M.obj}
    (za : M.mem z P.a) (zv : IU4102.void z) (dX : M.mem D P.X) :
    ZeroRoster M (read M D z) := by
  have d := (P.raw _).mp dX
  exact d.base _ _ (legal_read_old d.family za) zv

theorem zero_encode_inj (H : IU4102.ZF M.obj) {Y : M.obj}
    (hy : ∀ x, M.mem x Y ↔ IU4102.graph x (IU4102.el M.omega) Bits)
    {a b : M.obj} (aa : IU4102.graph a (IU4102.el M.omega) Bits)
    (bb : IU4102.graph b (IU4102.el M.omega) Bits)
    (e : IU4101ProductRows.zeroEncode a = IU4101ProductRows.zeroEncode b) : a = b := by
  let F := IU4101ProductRows.zero_cantor H hy
  have g := IU4101RawPayload.built_graph Y (P:=fun _ => True)
    ((FnV.rd (V.root M)).tape.v) (fun _ _ => trivial)
  have a' := (g.2 a _).mpr ⟨(hy a).mpr aa,rfl⟩
  have b' := (g.2 b _).mpr ⟨(hy b).mpr bb,rfl⟩
  exact F.inj _ _ _ a' (congrArg Real.v e |>.symm ▸ b')

theorem encode_bottom_datum (r : Real M) :
    IU4101ProductRows.zeroEncode (graphOf (bit r)) = r := by
  apply Real.by_bit
  intro i
  unfold IU4101ProductRows.zeroEncode
  rw [(graph_exists ((FnV.rd (V.const (graphOf (bit r)))).call (Num.norm (V.root M)))).bit_tape,
    (bitIn r).graph.fun_eq,bit_bool]


theorem letters_iff_same_roster (P : RawPlan M) {Y z D U : M.obj}
    (hy : ∀ x, M.mem x Y ↔ IU4102.graph x (IU4102.el M.omega) Bits)
    (za : M.mem z P.a) (zv : IU4102.void z) (dx : M.mem D P.X) (ux : M.mem U P.X) :
    (∀ v, letters z D v ↔ letters z U v) ↔ SameRoster z D U := by
  constructor
  · intro names
    have trans {a b : M.obj} (ax : M.mem a P.X) (bx : M.mem b P.X)
        (move : ∀ v, letters z a v → letters z b v) :
        ∀ v, RosterRange z a v → RosterRange z b v := by
      rintro v ⟨i,rfl⟩
      obtain ⟨j,e⟩ := move _ ⟨S i,rfl⟩
      rw [name_read_vertex] at e
      rcases casesN j with rfl|⟨k,rfl⟩
      · rw [name_read_dummy] at e
        exact (dummy_ne_letter _ (Real.ext e.symm)).elim
      · rw [name_read_vertex] at e
        exact ⟨k,zero_encode_inj P.H hy
          (IU4103.typed (physical_zero_roster za zv ax)
            (legal_read_old (physical_zero_roster za zv ax) i.ok)).2
          (IU4103.typed (physical_zero_roster za zv bx)
            (legal_read_old (physical_zero_roster za zv bx) k.ok)).2
          (letter_readback (Real.ext e))⟩
    exact fun v => ⟨trans dx ux (fun v => (names v).mp) v,trans ux dx (fun v => (names v).mpr) v⟩
  · intro sameness
    have trans {a b : M.obj} (move : ∀ v, RosterRange z a v → RosterRange z b v) :
        ∀ v, letters z a v → letters z b v := by
      rintro v ⟨i,rfl⟩
      rcases casesN i with rfl|⟨j,rfl⟩
      · exact ⟨0,by simp only [name_read_dummy]⟩
      · obtain ⟨k,e⟩ := move _ ⟨j,rfl⟩
        refine ⟨S k,?_⟩
        simp only [name_read_vertex,e]
    exact fun v => ⟨trans (fun v => (sameness v).mp) v,trans (fun v => (sameness v).mpr) v⟩

theorem zero_eval_read {w C a L W A G K M' T D J z f : M.obj}
    (e : RawEvaluation w C a L W A G K M' T D J)
    (za : M.mem z a) (zv : IU4102.void z) (v : IU4102.val J z f) :
    IU4102.val D z f := by
  obtain ⟨_,_,_,s⟩ := e.2 _ _ za v
  rcases s with ⟨rfl,_⟩|⟨_,⟨_,f⟩|⟨j,h,_⟩|⟨h,_⟩⟩
  · exact (zv z za).elim
  · exact f
  · exact (zv j ((h j).mpr (.inr rfl))).elim
  · exact (h.1 zv).elim

theorem zero_row_equality {P : RawPlan M} {L C E Q z x y : M.obj}
    (tw : IU4102.tower M.omega P.a L C E Q)
    (za : M.mem z P.a) (zv : IU4102.void z)
    (hx : IU4102.row C z x) (hy : IU4102.row C z y) :
    IU4102.rel E z x y ↔ x = y := by
  constructor
  · intro r
    obtain ⟨_,_,e⟩ := (IU4101.relSame P.H tw (.inl za)).mp r
    rcases e with ⟨_,h⟩|⟨j,s,_⟩|⟨h,_⟩
    · exact h
    · exact (zv j ((s j).mpr (.inr rfl))).elim
    · exact (h.1 zv).elim
  · rintro rfl
    exact (IU4101.relSame P.H tw (.inl za)).mpr ⟨hx,hx,.inl ⟨zv,rfl⟩⟩


theorem zero_hit_iff {P : RawPlan M} {L C E Q z D U : M.obj}
    (tw : IU4102.tower M.omega P.a L C E Q)
    (za : M.mem z P.a) (zv : IU4102.void z)
    (hD : RankedRoster M.omega C z (read M D z))
    (hU : RankedRoster M.omega C z (read M U z)) :
    (IU4102.hit E z (read M D z) (read M U z) ∧
      IU4102.hit E z (read M U z) (read M D z)) ↔ SameRoster z D U := by
  have one {x y : M.obj} (gx : RankedRoster M.omega C z (read M x z))
      (gy : RankedRoster M.omega C z (read M y z)) :
      IU4102.hit E z (read M x z) (read M y z) ↔
        ∀ v, RosterRange z x v → RosterRange z y v := by
    constructor
    · rintro h v ⟨i,rfl⟩
      have val := legal_read_old gx i.ok
      obtain ⟨j,b,w,r⟩ := h i.v _ val
      have ⟨jw,bC⟩ := IU4103.typed gy w
      let k : N M := ⟨j,jw⟩
      exact ⟨k,((zero_row_equality tw za zv (IU4103.typed gx val).2 bC).mp r).trans
        (read_old gy w).symm⟩
    · intro h i v iv
      let j : N M := ⟨i,(IU4103.typed gx iv).1⟩
      obtain ⟨k,e⟩ := h v ⟨j,(read_old gx iv).symm⟩
      have w := legal_read_old gy k.ok
      exact ⟨k.v,_,w,(zero_row_equality tw za zv (IU4103.typed gx iv).2
        (IU4103.typed gy w).2).mpr e⟩
  exact ⟨fun ⟨p,q⟩ v => ⟨(one hD hU).mp p v,(one hU hD).mp q v⟩,
    fun h => ⟨(one hD hU).mpr (fun v => (h v).mp),(one hU hD).mpr (fun v => (h v).mpr)⟩⟩

theorem genuine_evaluated_zero {P : RawPlan M} {L C E Q W A G K M' T B z D U : M.obj}
    (tw : IU4102.tower M.omega P.a L C E Q) (za : M.mem z P.a) (zv : IU4102.void z)
    (hB : IU4102.fam B (IU4102.el P.X))
    (eB : ∀ x J, IU4102.val B x J → RawEvaluation M.omega C P.a L W A G K M' T x J)
    (dx : M.mem D P.X) (ux : M.mem U P.X) :
    EvaluatedMatch B E z D U ↔ SameRoster z D U := by
  have fromJ (x J f : M.obj) (xj : IU4102.val B x J) (jv : IU4102.val J z f)
      (xx : M.mem x P.X) :
      f = read M x z ∧ RankedRoster M.omega C z (read M x z) := by
    have re := eB x J xj
    have id := (read_old ((P.raw _).mp xx).family (zero_eval_read re za zv jv)).symm
    exact ⟨id,id ▸ (re.2 _ _ za jv).choose_spec.2.1⟩
  constructor
  · rintro ⟨J,K',f,g,dj,uk,jf,kg,h1,h2⟩
    obtain ⟨rfl,rd⟩ := fromJ D J f dj jf dx
    obtain ⟨rfl,ru⟩ := fromJ U K' g uk kg ux
    exact (zero_hit_iff tw za zv rd ru).mp ⟨h1,h2⟩
  · intro same
    obtain ⟨J,dj⟩ := IU4103.total hB dx
    obtain ⟨K',uk⟩ := IU4103.total hB ux
    obtain ⟨f,jf⟩ := IU4103.total (eB _ _ dj).1 za
    obtain ⟨g,kg⟩ := IU4103.total (eB _ _ uk).1 za
    obtain ⟨rfl,rd⟩ := fromJ _ _ _ dj jf dx
    obtain ⟨rfl,ru⟩ := fromJ _ _ _ uk kg ux
    obtain ⟨h1,h2⟩ := (zero_hit_iff tw za zv rd ru).mpr same
    exact ⟨J,K',_,_,dj,uk,jf,kg,h1,h2⟩

theorem meet_zero_iff_roster {P : RawPlan M} {L C E Q W A G K M' T B z b R D U : M.obj}
    (tw : IU4102.tower M.omega P.a L C E Q) (za : M.mem z P.a) (zv : IU4102.void z)
    (one : IU4102.succ z b)
    (hB : IU4102.fam B (IU4102.el P.X))
    (eB : ∀ x J, IU4102.val B x J → RawEvaluation M.omega C P.a L W A G K M' T x J)
    (atRank : ∀ i D U, M.mem i P.a →
      (IU4102.rel R i D U ↔ M.mem D P.X ∧ M.mem U P.X ∧ EvaluatedMatch B E i D U))
    (dx : M.mem D P.X) (ux : M.mem U P.X) :
    IU4102.meet R b D U ↔ SameRoster z D U := by
  have eq : IU4102.meet R b D U ↔ IU4102.rel R z D U := by
    refine ⟨fun h => h _ ((one _).mpr (.inr rfl)),?_⟩
    intro h i ib
    rcases (one i).mp ib with e|rfl
    · exact (zv i e).elim
    · exact h
  exact eq.trans ((atRank _ _ _ za).trans
    ((and_iff_right dx).trans ((and_iff_right ux).trans (genuine_evaluated_zero tw za zv hB eB dx ux))))


theorem successor_in_tail (k : N M) : M.mem (S k).v (tailDomain M) := by
  refine (IU311Internal.mem_finiteComplement _ _).mpr ⟨(S k).ok,?_⟩
  intro n
  exact sn k (N.ext ((IU311Internal.singleton_iff_value _ _ _).mp n))

theorem selected_tail_contains {B x : M.obj}
    (hb : IU311Internal.ArrayOn M (tailDomain M) B) :
    M.mem x (IU311Internal.Values M B) ↔ ∃ k : N M, x = read M B (S k).v := by
  constructor
  · intro xm
    obtain ⟨_,i,p⟩ := (IU311Internal.mem_values _ _).mp xm
    obtain ⟨i',i'T,ei⟩ := (hb.1 _).mp p
    have e := op_inj ei
    obtain ⟨k,ks⟩ := positive_cases i'T
    exact ⟨k,e.2.trans (congrArg (read M B) ks)⟩
  · rintro ⟨k,rfl⟩
    apply (IU311Internal.mem_values _ _).mpr
    exact ⟨hb.2 _ (successor_in_tail k),_,(hb.1 _).mpr ⟨_,successor_in_tail k,rfl⟩⟩

theorem output_bottom_reads (P : RawPlan M) {z c pools Q x : M.obj} {r : Real M}
    (za : M.mem z P.a)
    (arr : IU311Internal.ArrayOn M (tailDomain M)
      (actualSelectedTail (IU311Internal.laterPools M pools) z x Q))
    (k : N M) :
    read M (read M (witnessedImage P z c pools Q r x) z) k.v =
      graphOf (bit (view M (read M (actualSelectedTail (IU311Internal.laterPools M pools) z x Q) (S k).v))) := by
  rw [witnessed_image_patch P z c pools Q r x arr,patch_read_same za]
  let board := attachZero pools r (actualSelectedTail (IU311Internal.laterPools M pools) z x Q)
  have bd := bottom_roster_actual board
  rw [read_old bd.1 (bd.2 k)]
  unfold bottomDatum
  rw [(attach_spec r arr).2.2 _ (successor_in_tail k)]

theorem output_payload_range_exact {P : RawPlan M} {z c pools Q x : M.obj} {r : Real M}
    (za : M.mem z P.a)
    (arr : IU311Internal.ArrayOn M (tailDomain M)
      (actualSelectedTail (IU311Internal.laterPools M pools) z x Q))
    (v : M.obj) :
    M.mem v (IU311Internal.Values M (actualSelectedTail (IU311Internal.laterPools M pools) z x Q)) ↔
      ∃ h, RosterRange z (witnessedImage P z c pools Q r x) h ∧ v = (IU4101ProductRows.zeroEncode h).v := by
  rw [selected_tail_contains arr]
  have rv (k : N M) :
      (view M (read M (actualSelectedTail (IU311Internal.laterPools M pools) z x Q) (S k).v)).v =
        read M (actualSelectedTail (IU311Internal.laterPools M pools) z x Q) (S k).v := by
    obtain ⟨u,eu⟩ := (IU311Internal.real_iff _ _).mp (arr.2 _ (successor_in_tail k))
    rw [eu,view_eq]
  constructor
  · rintro ⟨k,rfl⟩
    refine ⟨_,⟨k,rfl⟩,?_⟩
    rw [output_bottom_reads P za arr k,encode_bottom_datum,rv]
  · rintro ⟨_,⟨k,rfl⟩,e⟩
    refine ⟨k,e.trans ?_⟩
    rw [output_bottom_reads P za arr k,encode_bottom_datum,rv]

theorem witnessed_image_same_roster {P : RawPlan M} {Y z c pools Q x y K : M.obj} {r : Real M}
    (hy : ∀ x, M.mem x Y ↔ IU4102.graph x (IU4102.el M.omega) Bits)
    (za : M.mem z P.a) (zv : IU4102.void z)
    (raw : IU311Internal.Raw M (IU311Internal.laterPools M pools) K)
    (tests : IU311Internal.Tests M (tailDomain M) M.empty Q)
    (good : IU311Internal.RawGoodSections M (tailDomain M) Q (IU311Internal.laterPools M pools))
    (xx : M.mem x P.X) (yx : M.mem y P.X)
    (x'x : M.mem (witnessedImage P z c pools Q r x) P.X)
    (y'x : M.mem (witnessedImage P z c pools Q r y) P.X) :
    SameRoster z x y ↔ SameRoster z (witnessedImage P z c pools Q r x) (witnessedImage P z c pools Q r y) := by
  have gx := actual_selected_tail_good (z:=z) (X:=x) raw tests good
  have gy := actual_selected_tail_good (z:=z) (X:=y) raw tests good
  have arrx := gx.1
  have arry := gy.1
  let Enc (a v : M.obj) := ∃ h, RosterRange z (witnessedImage P z c pools Q r a) h ∧
    v = (IU4101ProductRows.zeroEncode h).v
  have ex (v : M.obj) : Enc x v ↔ outputRange (IU311Internal.laterPools M pools) z x v :=
    (output_payload_range_exact (c:=c) (r:=r) za arrx v).symm.trans
      ((gx.2.2.2 v).trans (output_range _ _ _ _).symm)
  have ey (v : M.obj) : Enc y v ↔ outputRange (IU311Internal.laterPools M pools) z y v :=
    (output_payload_range_exact (c:=c) (r:=r) za arry v).symm.trans
      ((gy.2.2.2 v).trans (output_range _ _ _ _).symm)
  have en :
      (∀ v, Enc x v ↔ Enc y v) ↔
        SameRoster z (witnessedImage P z c pools Q r x) (witnessedImage P z c pools Q r y) := by
    constructor
    · intro eq
      have take {s t : M.obj}
          (sx : M.mem (witnessedImage P z c pools Q r s) P.X)
          (tx : M.mem (witnessedImage P z c pools Q r t) P.X)
          (push : ∀ v, Enc s v → Enc t v) :
          ∀ h, RosterRange z (witnessedImage P z c pools Q r s) h →
            RosterRange z (witnessedImage P z c pools Q r t) h := by
        rintro h ⟨i,rfl⟩
        obtain ⟨_,⟨j,rfl⟩,e⟩ := push _ ⟨_,⟨i,rfl⟩,rfl⟩
        let a := physical_zero_roster za zv sx
        let b := physical_zero_roster za zv tx
        exact ⟨j,zero_encode_inj P.H hy
          (IU4103.typed a (legal_read_old a i.ok)).2
          (IU4103.typed b (legal_read_old b j.ok)).2 (Real.ext e)⟩
      exact fun h => ⟨take x'x y'x (fun v => (eq v).mp) h,take y'x x'x (fun v => (eq v).mpr) h⟩
    · intro eq v
      constructor
      · rintro ⟨h,p,e⟩; exact ⟨h,(eq _).mp p,e⟩
      · rintro ⟨h,p,e⟩; exact ⟨h,(eq _).mpr p,e⟩
  refine (letters_iff_same_roster P hy za zv xx yx).symm.trans
    ((same_range_iff_same_letters raw).symm.trans (Iff.trans ?_ en))
  constructor
  · exact fun eq v => (ex v).trans ((eq v).trans (ey v).symm)
  · exact fun eq v => (ex v).symm.trans ((eq v).trans (ey v))


theorem range_into_of_certified_bottom_image (P : RawPlan M)
    {L C E Q W A G K M' T B z b S D R ChartC pools testsObj pK g : M.obj}
    {rho : Real M}
    (tw : IU4102.tower M.omega P.a L C E Q)
    (za : M.mem z P.a) (zv : IU4102.void z) (one : IU4102.succ z b)
    (hB : IU4102.fam B (IU4102.el P.X))
    (eB : ∀ x J, IU4102.val B x J → RawEvaluation M.omega C P.a L W A G K M' T x J)
    (atRank : ∀ i D U, M.mem i P.a →
      (IU4102.rel S i D U ↔ M.mem D P.X ∧ M.mem U P.X ∧ EvaluatedMatch B E i D U))
    (raw : IU311Internal.Raw M (IU311Internal.laterPools M pools) pK)
    (tests : IU311Internal.Tests M (tailDomain M) M.empty testsObj)
    (good : IU311Internal.RawGoodSections M (tailDomain M) testsObj (IU311Internal.laterPools M pools))
    (core : IU4101.Core M.omega P.X R D)
    (gg : IU4102.graph g (IU4102.el P.X) (IU4102.el D))
    (bg : IU4101.Borel M.omega R R g)
    (vr : ∀ x, M.mem x P.X → IU4102.val g x (witnessedImage P z ChartC pools testsObj rho x)) :
    IU4101.RangeInto M.omega P.X R S b D := by
  have ze := IU4103.emptyEq P.H zv M.empty_spec
  subst z
  obtain ⟨Y,setY⟩ := IU4101.rowSet tw.1 (.inl za)
  have yty (x : M.obj) := (setY x).trans (IU4101TargetRows.zeroRow M tw (.inl za) x)
  refine ⟨g,gg,bg,?_⟩
  intro x y u v xu yv
  have tx := IU4103.typed gg xu
  have ty := IU4103.typed gg yv
  have eu := IU4103.unique gg xu (vr _ tx.1)
  have ev := IU4103.unique gg yv (vr _ ty.1)
  subst u v
  have ux := core.1 _ tx.2
  have vx := core.1 _ ty.2
  exact (meet_zero_iff_roster tw za zv one hB eB atRank tx.1 ty.1).trans
    ((witnessed_image_same_roster yty za zv raw tests good tx.1 ty.1 ux vx).trans
      (meet_zero_iff_roster tw za zv one hB eB atRank ux vx).symm)


/-- Actual first positive cut on the designated original evaluator. The
    signed clopen refinement uses the original carriers and prefix family;
    no assumption of range recoding, label agreement, or section is made. -/
theorem actual_first_prefix_range_into (P : RawPlan M)
    {L C E Q W A G K M' T B F' S Y p z b D R C' G' c : M.obj}
    (tw : IU4102.tower M.omega P.a L C E Q)
    (fixed : FixedDiagram M.omega P.a L C E Q W T A G K M' P.X B F' S Y p P.O)
    (za : M.mem z P.a) (zv : IU4102.void z) (one : IU4102.succ z b)
    (basis : Refined P C' R) (chart : Chart P.X R G' c) (dense : DenseChart G')
    (gcore : IU4101Cantor.CodedCore M G') (core : IU4101.Core M.omega P.X R D) :
    IU4101.RangeInto M.omega P.X R S b D := by
  obtain ⟨pools,Q',g,r,hg,bg,raw,tests,good,read⟩ :=
    actual_borel_bottom_image_certified P basis za zv chart dense gcore core
  exact range_into_of_certified_bottom_image P tw za zv one fixed.toFixedBank.family
    (fun x J v => ((fixed.toFixedBank.eval x J).mp v).2) fixed.atRank
    raw tests good core hg bg (fun x hx => (read x hx).1)

end IU4101ZeroPrefix
