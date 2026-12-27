import IU4101ActualSuccessorNOR
import IU4101ActualLimitNOR

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology
open IU4101NumericBorel IU4101RankLocalNOR IU4101ActualRankQueries IU4101ActualSuccessorNOR IU4101ActualLimitNOR
open IU4101RawCoordinates IU4101RawPayload IU4101UniformRankEquations IU4101LimitSemanticSplice
open IU4101LimitLocation IU4101LimitRungClasses IU4101LimitSlotBorel IU4102.Native Classical
noncomputable section
namespace IU4101AllRankNOR
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 48000000
set_option maxRecDepth 14500
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M

def zeroFlag (P : RawPlan M) (r : N M) := IU4102.void (rank P.I r)
def succFlag (P : RawPlan M) (r : N M) := ∃ i, IU4102.succ i (rank P.I r)
def limitFlag (P : RawPlan M) (r : N M) := IU4102.lim (rank P.I r)

theorem zero_flag_code (P : RawPlan M) : TestCode (zeroFlag P) :=
  fun dr => zero_code (rank_code (V.const P.I) dr)

theorem succ_flag_code (P : RawPlan M) : TestCode (succFlag P) := by
  intro Γ A r dr
  apply IU823FO.D.ex
  exact succ_code (V.last A) (rank_code (V.const P.I) dr.up)

theorem limit_flag_code (P : RawPlan M) : TestCode (limitFlag P) :=
  fun dr => IU4101RawCoordinates.limit_code (rank_code (V.const P.I) dr)

def onFlag {P : RawPlan M} {R B E : M.obj} (p : N M → Prop) (h : TestCode p)
    (b : Block P R (query P B E)) : Block P R (query P B E) :=
  andB (staticB (fun r _ => p r) (fun dr _ => h dr) (query_code P B E)) b

theorem on_flag_read {P : RawPlan M} {C R B E : M.obj} (basis : Refined P C R)
    (p : N M → Prop) (h : TestCode p) (b : Block P R (query P B E))
    {D : M.obj} (dx : M.mem D P.X) (r a : N M) :
    Denotes (onFlag p h b) D r a ↔ p r ∧ Denotes b D r a := by
  unfold onFlag
  exact (and_read _ _ _ _ _).trans
    (and_congr (static_read basis (fun r _ => p r) (fun dr _ => h dr) (query_code P B E) D dx r a) Iff.rfl)

def entire (P : RawPlan M) (R B E L W T : M.obj) : Block P R (query P B E) :=
  onFlag (active P) (active_code P)
    (orB (onFlag (zeroFlag P) (zero_flag_code P) (zeroB P R B E))
      (orB (onFlag (succFlag P) (succ_flag_code P) (succB P R B E T))
        (onFlag (limitFlag P) (limit_flag_code P) (limitB P R B E L W))))

theorem entire_read {P : RawPlan M} {C R L C₀ E Q W T A G K M' B F' S Y p : M.obj}
    (basis : Refined P C R)
    (diagram : FixedDiagram M.omega P.a L C₀ E Q W T A G K M' P.X B F' S Y p P.O)
    (tw : IU4102.tower M.omega P.a L C₀ E Q) (lad : IU4102.ladder M.omega P.a L)
    (ha : IU4102.ord P.a) {D : M.obj} (dx : M.mem D P.X) (r a : N M) :
    Denotes (entire P R B E L W T) D r a ↔
      active P r ∧ Eqv B E (rank P.I r) D (lo a) (hi a) := by
  unfold entire
  rw [on_flag_read basis _ _ _ dx,or_read,or_read,on_flag_read basis _ _ _ dx,
    on_flag_read basis _ _ _ dx,on_flag_read basis _ _ _ dx]
  apply and_congr_right
  intro ok
  let j := rank P.I r
  have ja : M.mem j P.a := active_mem ok
  let bank := diagram.toFixedBank
  let hw := bank.toFixedHardware
  obtain ⟨J,v⟩ := IU4103.total bank.family dx
  have ev := ((bank.eval _ _).mp v).2
  obtain ⟨f,jf⟩ := IU4103.total ev.1 ja
  obtain ⟨_,_,_,step⟩ := ev.2 j f ja jf
  rcases step with ⟨e,_⟩|⟨_,⟨z,_⟩|⟨i,s,_⟩|⟨l,_⟩⟩
  · exact (IU4101.irref P.H _ (e ▸ ja)).elim
  · have bads : ¬ succFlag P r := fun ⟨i,s⟩ => z i ((s i).mpr (.inr rfl))
    have badl : ¬ limitFlag P r := fun l => l.1 z
    have zz : zeroFlag P r := z
    rw [and_iff_right zz]
    simp only [bads,badl,false_and,or_false]
    exact (zero_read basis ok z dx a).trans (actual_zero_eq diagram tw ja z dx (lo a) (hi a)).symm
  · have badz : ¬ zeroFlag P r := fun z => z i ((s i).mpr (.inr rfl))
    have badl : ¬ limitFlag P r := fun l => l.2 ⟨i,s⟩
    have ss : succFlag P r := ⟨i,s⟩
    have ia := ha.1 j ja i ((s i).mpr (.inr rfl))
    obtain ⟨Z,jZ⟩ := IU4103.total hw.layout.parents ⟨ja,i,s⟩
    have eq : plane P T r = Z := read_old hw.layout.parents jZ
    have plan := hw.layout.plan j i Z jZ s
    simp only [badz,badl,ss,false_and,true_and,or_false,false_or]
    exact (succ_read basis ha ok ia s (eq.symm ▸ plan) dx a).trans
      (eq.symm ▸ (actual_successor_eq diagram tw lad ha ia ja s dx jZ (lo a) (hi a)).symm)
  · have badz : ¬ zeroFlag P r := l.1
    have bads : ¬ succFlag P r := l.2
    have ll : limitFlag P r := l
    simp only [badz,bads,ll,false_and,true_and,false_or]
    exact (limit_read basis lad ha hw.layout ok l dx a).trans (actual_limit_eq diagram tw lad ha ja l dx (lo a) (hi a)).symm

/-- A single internally founded original-basis NOR matrix for genuine
    same-source evaluator equality at every actually numbered rank.
    All recursive calls follow the literal predecessor, physical parent,
    or actual limit rung of the fixed diagram. No lower-rung Borel
    family, no new carrier, and no ambient choice of circuit per rank. -/
theorem all_rank_original_eqv {P : RawPlan M} {C R L C₀ E Q W T A G K M' B F' S Y p : M.obj}
    (basis : Refined P C R)
    (diagram : FixedDiagram M.omega P.a L C₀ E Q W T A G K M' P.X B F' S Y p P.O)
    (tw : IU4102.tower M.omega P.a L C₀ E Q) (lad : IU4102.ladder M.omega P.a L)
    (ha : IU4102.ord P.a) :
    Presented R P.X (query P B E) :=
  close (entire P R B E L W T)
    (fun D dx q => entire_read basis diagram tw lad ha (D:=D) dx (lo q) (hi q))

/-- The one global circuit supplies the previously separate uniform
    limit-rung inlet on the original ladder, not a list of finite checks. -/
theorem actual_uniform_rung_eq {P : RawPlan M} {C R L C₀ E Q W T A G K M' B F' S Y p u : M.obj}
    (basis : Refined P C R)
    (diagram : FixedDiagram M.omega P.a L C₀ E Q W T A G K M' P.X B F' S Y p P.O)
    (tw : IU4102.tower M.omega P.a L C₀ E Q) (lad : IU4102.ladder M.omega P.a L)
    (ha : IU4102.ord P.a) (ua : M.mem u P.a) (lu : IU4102.lim u) :
    Presented R P.X (RungEq (actualRungs L C₀ E B u)) := by
  let bank := diagram.toFixedBank
  let plan := bank.toFixedHardware.layout
  let inp (v : N M) := cp (asN M (read M P.I (rung L u (lo v)))) (hi v)
  have code : MapCode inp := fun d =>
    (Num.norm ((V.const P.I).rd (rung_code L u d.lo))).cp d.hi
  refine ((all_rank_original_eqv basis diagram tw lad ha).pull code).congr (fun D dx v => ?_)
  let n := lo v
  obtain ⟨s,ns⟩ := (plan.omegaSlots u ua lu n.v).mpr n.ok
  have sr := IU4101LimitLocation.rung_read lad ns
  have sa := ha.1 u ua s (ladderRankBelow lad ns)
  have iv := legal_read_old P.index sa
  let j : N M := ⟨_,(IU4103.typed P.index iv).2⟩
  have ⟨rk,ok⟩ := active_read (P:=P) (r:=j) iv
  have je : asN M (read M P.I (rung L u n)) = j := by
    rw [sr,show read M P.I s = j.v from rfl,asN_v]
  obtain ⟨J,vJ⟩ := IU4103.total bank.family dx
  have ev := ((bank.eval _ _).mp vJ).2
  obtain ⟨f,vf⟩ := IU4103.total ev.1 sa
  have e (k : N M) : evaluated B s D k = read M f k.v := by
    unfold evaluated
    rw [read_old bank.family vJ,read_old ev.1 vf]
  have compare := actual_rungs_correct diagram tw lad ha ua n s ns vJ vJ vf vf (lo (hi v)) (hi (hi v))
  change query P B E D (inp v) ↔ _
  unfold inp query
  change (active P (lo (cp (asN M (read M P.I (rung L u n))) (hi v))) ∧ _) ↔ _
  rw [je,lo_cp,hi_cp, and_iff_right ok,rk]
  unfold Eqv
  rw [e,e]
  exact compare

end IU4101AllRankNOR
