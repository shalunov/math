import IU4101OrdinalGateCircuit

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology
open IU4101ZeroPrefix IU4101LimitSemanticSplice IU4101EarlySemanticChain IU4101SuccessorPrefix IU4101LimitLocation IU4101LimitRungClasses
open IU4102.Native Classical
noncomputable section
namespace IU4101UniformRankEquations
universe u
variable {M : Model.{u}} {Γ : Type u} {A₀ : Ctx M Γ}
set_option maxHeartbeats 35000000
set_option maxRecDepth 12000
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M

def Eqv (B E r D : M.obj) (k l : N M) :=
  IU4102.rel E r (evaluated B r D k) (evaluated B r D l)

theorem eqv_code (B E : M.obj) {r D : Γ → M.obj} {k l : Γ → N M}
    (dr : V A₀ r) (dD : V A₀ D) (dk : Num A₀ k) (dl : Num A₀ l) :
    IU823FO.D A₀ (fun t => Eqv B E (r t) (D t) (k t) (l t)) :=
  rel_code dr (evaluated_code B dr dD dk) (evaluated_code B dr dD dl)

def Forward (B E i D U V : M.obj) :=
  ∀ k : N M, M.mem k.v U → ∃ l : N M, M.mem l.v V ∧ Eqv B E i D k l

def ParentTest (B E Z D : M.obj) (k l : N M) :=
  ((¬ ∃ r n, ParentCoord Z k.v r n) ∧ (¬ ∃ r n, ParentCoord Z l.v r n)) ∨
    ∃ (r : M.obj) (n m : N M), ParentCoord Z k.v r n.v ∧ ParentCoord Z l.v r m.v ∧ Eqv B E r D n m

theorem forward_iff {P : RawPlan M} {L C W T A G K M' B E D J i f U V : M.obj}
    (bank : FixedBank M.omega P.a L C E W T A G K M' P.X B)
    (v : IU4102.val B D J) (vf : IU4102.val J i f) (ia : M.mem i P.a)
    (ur : IU4102.sub U M.omega) :
    SelectedMatch E i U V f f ↔ Forward B E i D U V := by
  let ev := ((bank.eval _ _).mp v).2
  have fr := (ev.2 _ _ ia vf).choose_spec.2.1
  have ed (k : N M) : evaluated B i D k = read M f k.v := by
    unfold evaluated
    rw [read_old bank.family v,read_old ev.1 vf]
  constructor
  · intro h k ku
    obtain ⟨m,y,mv,my,rel⟩ := h _ _ ku (legal_read_old fr k.ok)
    let l : N M := ⟨m,(IU4103.typed fr my).1⟩
    refine ⟨l,mv,?_⟩
    unfold Eqv
    rw [ed,ed,show l.v = m from rfl,read_old fr my]
    exact rel
  · intro h k x ku kx
    let n : N M := ⟨k,ur _ ku⟩
    obtain ⟨m,mv,e⟩ := h n ku
    have evr : IU4102.rel E i x (read M f m.v) := by
      unfold Eqv at e
      rwa [ed,ed,show n.v = k from rfl,read_old fr kx] at e
    exact ⟨m.v,_,mv,legal_read_old fr m.ok,evr⟩

theorem parent_test_exact {P : RawPlan M} {L C W T A G K M' B E D J i j R Z : M.obj}
    (bank : FixedBank M.omega P.a L C E W T A G K M' P.X B)
    (ha : IU4102.ord P.a) (ja : M.mem j P.a) (sj : IU4102.succ i j)
    (v : IU4102.val B D J) (pl : ParentPlan M.omega i Z)
    (past : IU4103.past J j R) (gR : IU4102.fam R (IU4102.el j)) (k l : N M) :
    ParentKernel E Z R R k.v l.v ↔ ParentTest B E Z D k l := by
  let ev := ((bank.eval _ _).mp v).2
  have eval {r f : M.obj} (h : IU4102.val R r f) (n : N M) :
      RankedRoster M.omega C r f ∧ evaluated B r D n = read M f n.v := by
    have rr := (IU4103.valPast past).mp h
    refine ⟨(ev.2 _ _ (ha.1 j ja r rr.1) rr.2).choose_spec.2.1,?_⟩
    unfold evaluated
    rw [read_old bank.family v,read_old ev.1 rr.2]
  constructor
  · rintro (no|⟨r,x,y,⟨n,f,addr,rf,nx⟩,⟨m,g,addr',rg,my⟩,eq⟩)
    · exact .inl no
    · let j₀ : N M := ⟨n,(pl.typed _ _ _ addr).2.2⟩
      let j₁ : N M := ⟨m,(pl.typed _ _ _ addr').2.2⟩
      have e := eval rf j₀
      have e' := eval rg j₁
      refine .inr ⟨r,j₀,j₁,addr,addr',?_⟩
      unfold Eqv
      rwa [e.2,e'.2,show j₀.v = n from rfl,show j₁.v = m from rfl,read_old e.1 nx,read_old e'.1 my]
  · rintro (no|⟨r,n,m,an,am,eq⟩)
    · exact .inl no
    · have rj := (sj r).mpr (pl.typed _ _ _ an).2.1
      obtain ⟨f,rf⟩ := IU4103.total gR rj
      have e := eval rf n
      have e' := eval rf m
      exact .inr ⟨r,_,_,⟨n.v,f,an,rf,legal_read_old e.1 n.ok⟩,
        ⟨m.v,f,am,rf,legal_read_old e'.1 m.ok⟩,e.2 ▸ e'.2 ▸ eq⟩

/-- One fixed-diagram equation for every actual successor, including
    addressed successors with a proper parent. The recursive queries are
    only at the predecessor or literal earlier parent rank, even when
    the successor index is nonstandard in the model. -/
theorem actual_successor_eq {P : RawPlan M}
    {L C E Q W T A G K M' B F' S Y p i j D Z : M.obj}
    (diagram : FixedDiagram M.omega P.a L C E Q W T A G K M' P.X B F' S Y p P.O)
    (tw : IU4102.tower M.omega P.a L C E Q) (lad : IU4102.ladder M.omega P.a L) (ha : IU4102.ord P.a)
    (ia : M.mem i P.a) (ja : M.mem j P.a) (sj : IU4102.succ i j)
    (dx : M.mem D P.X) (jZ : IU4102.val T j Z) (k l : N M) :
    Eqv B E j D k l ↔
      Forward B E i D (rawPath j D k) (rawPath j D l) ∧
      Forward B E i D (rawPath j D l) (rawPath j D k) ∧ ParentTest B E Z D k l := by
  let bank := diagram.toFixedBank
  let hw := bank.toFixedHardware
  obtain ⟨J,v⟩ := IU4103.total bank.family dx
  have ev := ((bank.eval _ _).mp v).2
  obtain ⟨f,vf⟩ := IU4103.total ev.1 ja
  obtain ⟨R,pr,fr,Z₁,d,f₀,g,h,e,j₁,vd,prf,vg,vh,ve,ar⟩ :=
    actual_successor_eval_read P ev ja sj vf
  have e₁ := IU4103.unique hw.layout.parents j₁ jZ
  subst Z₁
  have dom : (fun s : M.obj => s ∈ j ∧ IU4102.el P.a s) = IU4102.el j :=
    funext fun s => propext (and_iff_left_of_imp fun e => ha.1 j ja s e)
  have gR : IU4102.fam R (IU4102.el j) := dom ▸ IU4102.Native.familyPast ev.1 pr
  have good (r z : M.obj) (e : IU4102.val R r z) : RankedRoster M.omega C r z :=
    (ev.2 _ _ (ha.1 j ja r (IU4103.typed gR e).1) ((IU4103.valPast pr).mp e).2).choose_spec.2.1
  have before := ((IU4103.valPast pr).mp prf).2
  have pl := hw.layout.plan j i Z jZ sj
  have raw := (bank.raw D).mp dx
  have gg := raw.successor j i d vd sj
  have dk := legal_read_old gg k.ok
  have dl := legal_read_old gg l.ok
  have one (r s n m : M.obj) (pk : ParentCoord Z k.v r n) (pl : ParentCoord Z l.v s m) :=
    physicalParentRank P.H lad hw.spaced ((hw.parents j Z k.v r n jZ).mp pk)
      ((hw.parents j Z l.v s m jZ).mp pl)
  have out := actualSuccessorSlotKernel P.H P.hw ha lad tw (.inl ja) sj hw.defaults hw.codes
    hw.reads pl gR gR good good one (hw.tags _ _ _ vg vh) gg gg
    (good _ _ prf) (good _ _ prf) dk dl
    ((ar.2 _ _).mp (legal_read_old fr k.ok)).2 ((ar.2 _ _).mp (legal_read_old fr l.ok)).2
  have fwd := forward_iff (V:=read M d l.v) bank v before ia (IU4103.typed gg dk).2
  have rev := forward_iff (V:=read M d k.v) bank v before ia (IU4103.typed gg dl).2
  have parent := parent_test_exact bank ha ja sj v pl pr gR k l
  unfold Eqv evaluated rawPath
  rw [read_old bank.family v,read_old ev.1 vf,read_old raw.family vd]
  exact out.trans (and_congr fwd (and_congr rev parent))

/-- At the base rank the actual fixed evaluator reads exactly the
    raw binary-signature graph, with exact equality of every digit. -/
theorem actual_zero_eq {P : RawPlan M}
    {L C E Q W T A G K M' B F' S Y p z D : M.obj}
    (diagram : FixedDiagram M.omega P.a L C E Q W T A G K M' P.X B F' S Y p P.O)
    (tw : IU4102.tower M.omega P.a L C E Q)
    (za : M.mem z P.a) (zv : IU4102.void z) (dx : M.mem D P.X) (k l : N M) :
    Eqv B E z D k l ↔ ∀ n : N M, read M (rawPath z D k) n.v = read M (rawPath z D l) n.v := by
  let bank := diagram.toFixedBank
  obtain ⟨J,v⟩ := IU4103.total bank.family dx
  have ev := ((bank.eval _ _).mp v).2
  obtain ⟨f,vf⟩ := IU4103.total ev.1 za
  obtain ⟨_,_,fr,step⟩ := ev.2 z f za vf
  have d : IU4102.val D z f := by
    rcases step with ⟨rfl,_⟩|⟨_,⟨_,zv⟩|⟨j,s,_⟩|⟨h,_⟩⟩
    · exact (IU4101.irref P.H _ za).elim
    · exact zv
    · exact (zv j ((s j).mpr (.inr rfl))).elim
    · exact (h.1 zv).elim
  have raw := (bank.raw D).mp dx
  have gg := raw.base z f d zv
  have fk := legal_read_old fr k.ok
  have fl := legal_read_old fr l.ok
  have gk := (IU4103.typed gg (legal_read_old gg k.ok)).2
  have gl := (IU4103.typed gg (legal_read_old gg l.ok)).2
  unfold Eqv evaluated rawPath
  rw [read_old bank.family v,read_old ev.1 vf,read_old raw.family d]
  refine (zero_row_equality tw za zv (IU4103.typed fr fk).2 (IU4103.typed fr fl).2).trans ?_
  constructor
  · intro e n
    exact congrArg (fun w => read M w n.v) e
  · intro e
    apply IU4102.Native.graphValUnique P.H gk gl
    intro n y
    constructor
    · intro v
      let j : N M := ⟨n,(IU4103.typed gk v).1⟩
      exact ((e j).symm.trans (read_old gk v)) ▸ legal_read_old gl j.ok
    · intro v
      let j : N M := ⟨n,(IU4103.typed gl v).1⟩
      exact ((e j).trans (read_old gl v)) ▸ legal_read_old gk j.ok

/-- At a nonzero limit the uniform old-rank query uses the literal
    branch addresses and nothing else. All recursive targets are at
    actual rungs strictly below the limit ordinal. -/
theorem actual_limit_eq {P : RawPlan M}
    {L C E Q W T A G K M' B F' S Y p u D : M.obj}
    (diagram : FixedDiagram M.omega P.a L C E Q W T A G K M' P.X B F' S Y p P.O)
    (tw : IU4102.tower M.omega P.a L C E Q) (lad : IU4102.ladder M.omega P.a L) (ha : IU4102.ord P.a)
    (ua : M.mem u P.a) (lu : IU4102.lim u) (dx : M.mem D P.X) (k l : N M) :
    Eqv B E u D k l ↔ ∀ n : N M,
      Eqv B E (rung L u n) D (asN M (address L W u (rawPath u D k) n))
        (asN M (address L W u (rawPath u D l) n)) := by
  let bank := diagram.toFixedBank
  obtain ⟨J,v⟩ := IU4103.total bank.family dx
  have ev := ((bank.eval _ _).mp v).2
  obtain ⟨f,uf⟩ := IU4103.total ev.1 ua
  let c := actualRungs L C E B u
  have ec : Compare (limitBank c L W u) B E u := actual_coded_limit_compare diagram tw lad ha ua lu
  have e := ec v v uf uf k l
  have er (m : N M) : evaluated B u D m = read M f m.v := by
    unfold evaluated
    rw [read_old bank.family v,read_old ev.1 uf]
  change IU4102.rel E u (evaluated B u D k) (evaluated B u D l) ↔ _
  rw [er,er]
  refine e.trans ?_
  change interpretation c L W u D k = interpretation c L W u D l ↔ _
  have pk := interpretation_spec c L W u D k
  have pl := interpretation_spec c L W u D l
  have each (n : N M) :
      read M (interpretation c L W u D k) n.v = read M (interpretation c L W u D l) n.v ↔
      IU4102.rel E (rung L u n) (evaluated B (rung L u n) D (asN M (address L W u (rawPath u D k) n)))
        (evaluated B (rung L u n) D (asN M (address L W u (rawPath u D l) n))) := by
    obtain ⟨r,nr⟩ := (bank.toFixedHardware.layout.omegaSlots u ua lu n.v).mpr n.ok
    have er := rung_read lad nr
    have ra := ha.1 u ua r (ladderRankBelow lad nr)
    obtain ⟨g,rg⟩ := IU4103.total ev.1 ra
    have rkg := (ev.2 _ _ ra rg).choose_spec.2.1
    let j := asN M (address L W u (rawPath u D k) n)
    have cg : IU4102.row C r (evaluated B r D j) := by
      unfold evaluated
      rw [read_old bank.family v,read_old ev.1 rg]
      exact (IU4103.typed rkg (legal_read_old rkg j.ok)).2
    rw [pk.2 n,pl.2 n]
    unfold coordinate c actualRungs
    dsimp only
    rw [er]
    exact class_at_eq tw lad ha ra cg
  constructor
  · intro e' n
    exact (each n).mp (congrArg (fun x => read M x n.v) e')
  · intro old
    apply IU311Internal.On.ext pk.1 pl.1
    intro n hn
    exact (each ⟨n,hn⟩).mpr (old ⟨n,hn⟩)

end IU4101UniformRankEquations
