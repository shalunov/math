import IU4101LimitLocation
import IU4102CrossLimitKernel

open IU16410 IU823FO IU4101ADRecoding IU4101PhysicalTopology IU4101ChartLift
open IU4101SemanticSuccessor IU4101EarlySemanticChain IU4101LimitLocation
open IU4102.Native Classical
noncomputable section
namespace IU4101LimitSemanticSplice
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 34000000
set_option maxRecDepth 11000
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M

/-- A single internal evaluator for all actual rung positions, rather
    than a meta-level list of unrelated per-rank witnesses. -/
structure RungValues (M : Model.{u}) where
  cap : M.obj
  value : M.obj → N M → N M → M.obj
  bounded : ∀ D n k, M.mem (value D n k) cap
  internal : ∀ {Γ : Type u} {A : Ctx M Γ} {D : Γ → M.obj} {n k : Γ → N M},
    V A D → Num A n → Num A k → V A (fun p => value (D p) (n p) (k p))

def RungCorrect (c : RungValues M) (B E L u : M.obj) :=
  ∀ (n : N M) (r : M.obj), IU4102.rel L u n.v r →
    ∀ {D U J J' f t : M.obj}, IU4102.val B D J → IU4102.val B U J' →
      IU4102.val J r f → IU4102.val J' r t → ∀ k l : N M,
      IU4102.rel E r (read M f k.v) (read M t l.v) ↔ c.value D n k = c.value U n l

def coordinate (c : RungValues M) (L W u D : M.obj) (k n : N M) :=
  c.value D n (asN M (address L W u (rawPath u D k) n))

theorem coordinate_code {Γ : Type u} {A : Ctx M Γ} (c : RungValues M) (L W u : M.obj)
    {D : Γ → M.obj} {k n : Γ → N M} (dD : V A D) (dk : Num A k) (dn : Num A n) :
    V A (fun s => coordinate c L W u (D s) (k s) (n s)) :=
  c.internal dD dn (address_code L W u (raw_path_code u dD dk) dn)

def interpretation (c : RungValues M) (L W u D : M.obj) (k : N M) :=
  IU311Internal.tab M M.omega (fun n => coordinate c L W u D k (asN M n))

theorem interpretation_spec (c : RungValues M) (L W u D : M.obj) (k : N M) :
    IU311Internal.On M M.omega (interpretation c L W u D k) ∧
      ∀ n : N M, read M (interpretation c L W u D k) n.v = coordinate c L W u D k n := by
  have spec := IU311Internal.tab_spec M.omega
    (coordinate_code c L W u (V.const D) (Num.const k) (Num.norm (V.root M)))
  exact ⟨spec.1,fun n => by simpa only [interpretation,asN_v] using spec.2 _ n.ok⟩

def limitBank (c : RungValues M) (L W u : M.obj) : ValueBank M where
  cap := IU311Internal.GraphBound M M.omega c.cap
  value := interpretation c L W u
  bounded := fun D k => IU311Internal.graph_bound (interpretation_spec c L W u D k).1
    (fun n hn => by
      rw [(interpretation_spec c L W u D k).2 ⟨n,hn⟩]
      exact c.bounded _ _ _)
  internal := fun dx dk => IU311Internal.vTab (V.const M.omega)
    (coordinate_code c L W u dx.up dk.up (Num.norm (V.last _)))

/-- At a nonzero limit the fixed evaluator exposes exactly its original
    addressed roster assembled from the raw branch family. -/
theorem limit_eval_read (P : RawPlan M) {L C W T A G K M' D J u f : M.obj}
    (ev : RawEvaluation M.omega C P.a L W A G K M' T D J)
    (ua : M.mem u P.a) (lu : IU4102.lim u) (uf : IU4102.val J u f) :
    ∃ R, IU4103.past J u R ∧ RankedRoster M.omega C u f ∧
      ∃ d, IU4102.val D u d ∧ AddressLimitRoster M.omega C L W R u d f := by
  obtain ⟨R,pr,typed,step⟩ := ev.2 u f ua uf
  refine ⟨R,pr,typed,?_⟩
  rcases step with ⟨rfl,_⟩|⟨_,⟨z,_⟩|⟨i,s,_⟩|⟨_,d,dv,out⟩⟩
  · exact (IU4101.irref P.H _ ua).elim
  · exact (lu.1 z).elim
  · exact (lu.2 ⟨i,s⟩).elim
  · exact ⟨d,dv,out⟩

theorem path_value_original (P : RawPlan M)
    {L C W T A G K M' D J u R p f x : M.obj}
    (lad : IU4102.ladder M.omega P.a L) (words : PhysicalWordBijections M.omega P.a L W)
    (ha : IU4102.ord P.a) (ua : M.mem u P.a)
    (ev : RawEvaluation M.omega C P.a L W A G K M' T D J)
    (pr : IU4103.past J u R) (po : PathOutput M.omega L W R u p f)
    {n : N M} (nx : IU4102.val f n.v x) :
    ∃ (g : M.obj) (k : N M), IU4102.rel L u n.v (rung L u n) ∧ IU4102.val J (rung L u n) g ∧
      k = asN M (address L W u p n) ∧ read M g k.v = x := by
  obtain ⟨r,k,g,loc,rg,gx⟩ := physicalLocationOfPick ((po.2 _ _).mp nx).2
  have ⟨ar,ak,kw⟩ := actual_location_read P lad words ua loc
  obtain ⟨_,_,nr,_,_,_⟩ := loc
  have jr := ((IU4103.valPast pr).mp rg).2
  have ra := ha.1 u ua r (ladderRankBelow lad nr)
  have gr := (ev.2 _ _ ra jr).choose_spec.2.1
  let m : N M := ⟨k,kw⟩
  exact ⟨g,m,ar.symm ▸ nr,ar.symm ▸ jr,by rw [ak,show k = m.v from rfl,asN_v],read_old gr gx⟩

/-- Genuine internally coded limit values from one coherent rung
    evaluator. The original limit kernel, not a new equivalence, compares
    them. No cross-source chart or simultaneous reindexing is assumed. -/
theorem actual_limit_splice {P : RawPlan M}
    {L C E Q W T A G K M' B F' S Y p u : M.obj}
    (diagram : FixedDiagram M.omega P.a L C E Q W T A G K M' P.X B F' S Y p P.O)
    (tw : IU4102.tower M.omega P.a L C E Q) (lad : IU4102.ladder M.omega P.a L) (ha : IU4102.ord P.a)
    (ua : M.mem u P.a) (lu : IU4102.lim u)
    (c : RungValues M) (lower : RungCorrect c B E L u) :
    Compare (limitBank c L W u) B E u := by
  intro D U J J' f t v w vf wt k l
  let bank := diagram.toFixedBank
  let hw := bank.toFixedHardware
  obtain ⟨dx,left⟩ := (bank.eval _ _).mp v
  obtain ⟨ux,right⟩ := (bank.eval _ _).mp w
  obtain ⟨R,pr,fr,d,ud,adr⟩ := limit_eval_read P left ua lu vf
  obtain ⟨R',ps,tr,d',ud',atr⟩ := limit_eval_read P right ua lu wt
  obtain ⟨_,path,kp,po⟩ := (adr.2 _ _).mp (legal_read_old fr k.ok)
  obtain ⟨_,path',lp,pq⟩ := (atr.2 _ _).mp (legal_read_old tr l.ok)
  have dRaw := (bank.raw D).mp dx
  have tRaw := (bank.raw U).mp ux
  have ep : rawPath u D k = path := by
    unfold rawPath
    rw [read_old dRaw.family ud,read_old (dRaw.limit u d ud lu) kp]
  have eq : rawPath u U l = path' := by
    unfold rawPath
    rw [read_old tRaw.family ud',read_old (tRaw.limit u d' ud' lu) lp]
  have cd := (IU4103.typed fr (legal_read_old fr k.ok)).2
  have ct := (IU4103.typed tr (legal_read_old tr l.ok)).2
  refine (limitValueKernel P.H tw (.inl ua) lu cd ct).trans ?_
  have p₀ := interpretation_spec c L W u D k
  have q₀ := interpretation_spec c L W u U l
  have digit {n : N M} {x y : M.obj}
      (nx : IU4102.val (read M f k.v) n.v x) (ny : IU4102.val (read M t l.v) n.v y) :
      IU4102.rel E (rung L u n) x y ↔
        read M (interpretation c L W u D k) n.v = read M (interpretation c L W u U l) n.v := by
    obtain ⟨g,m,nr,jg,hm,ex⟩ := path_value_original P lad hw.words ha ua left pr po nx
    obtain ⟨g',m',_,jg',hm',ey⟩ := path_value_original P lad hw.words ha ua right ps pq ny
    rw [p₀.2 n,q₀.2 n,←ex,←ey]
    unfold coordinate
    rw [ep,eq,←hm,←hm']
    exact lower n _ nr v w jg jg' m m'
  constructor
  · intro h
    apply IU311Internal.On.ext p₀.1 q₀.1
    intro n nw
    let m : N M := ⟨n,nw⟩
    obtain ⟨x,nx⟩ := IU4103.total po.1 nw
    obtain ⟨y,ny⟩ := IU4103.total pq.1 nw
    obtain ⟨_,_,nr,_,_,_⟩ := path_value_original P lad hw.words ha ua left pr po (n:=m) nx
    exact (digit (n:=m) nx ny).mp (h _ _ _ _ nr nx ny)
  · intro e n r x y nr nx ny
    have nw := (hw.layout.omegaSlots u ua lu n).mp ⟨r,nr⟩
    let m : N M := ⟨n,nw⟩
    have rr := rung_read lad (n:=m) nr
    exact rr ▸ (digit (n:=m) nx ny).mpr (congrArg (fun d => read M d n) e)

end IU4101LimitSemanticSplice
