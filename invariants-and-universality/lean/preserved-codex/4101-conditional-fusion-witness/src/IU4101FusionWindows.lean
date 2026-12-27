import IU4101FusionTests
import IU4101AllRankNOR
import IU4101NumericBorelTrace

open IU4101RawNameCircuit IU4101CircuitExtension IU4101DepthSort IU4101SortedDemandClosure
open IU4101FiniteTreeExtension IU4101ConeSupport IU4101SignedDemandRoster
open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology IU4101RawPayload
open IU4101SingleMatching IU4101SingleTreeDock IU4101TemporaryTreeCompletion IU4101ClosedShapeCode
open IU4101MatchingCertificate IU4101TypedGuardTests IU4101SignedBasis IU4101FiniteBasis
open IU4101CoreRequestSequence IU4101ActualRankQueries IU4101NumericBorel IU4102.Native Classical
noncomputable section
namespace IU4101Fusion
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
attribute [local instance] instMem
set_option maxHeartbeats 32000000
set_option maxRecDepth 13000

/-- A finite input observation consists of one original physical basis row
and two internally finite words of yes and no queries to the actual tower. -/
def ListHolds (Q : M.obj → N M → Prop) (x : M.obj) (w : N M) :=
  ∀ j : N M, j < lo w → Q x (look w j)

def Seen (P : RawPlan M) (R B E x : M.obj) (v : N M) :=
  IU4102.row R (lo v).v x ∧ ListHolds (query P B E) x (lo (hi v)) ∧
    ListHolds (fun y j => ¬ query P B E y j) x (hi (hi v))

theorem seen_code (P : RawPlan M) (R B E : M.obj)
    {x : Γ → M.obj} {v : Γ → N M} (dx : V A x) (dv : Num A v) :
    D A (fun a => Seen P R B E (x a) (v a)) := by
  apply D.and (IU4101RawNameCircuit.row_code (V.const R) dx dv.lo)
  let i := Num.norm (V.last A)
  exact (D.allN ((i.lt dv.up.hi.lo.lo).imp (query_code P B E dx.up (dv.up.hi.lo.look i)))).and
    (D.allN ((i.lt dv.up.hi.hi.lo).imp (query_code P B E dx.up (dv.up.hi.hi.look i)).neg))

theorem row_presented (X R : M.obj) :
    Presented R X (fun x j => IU4102.row R j.v x) := by
  obtain ⟨K,ml,wf,ev⟩ := actual_negated_union_circuit R (· = ·) (fun a b => a.eq b)
  have p : Presented R X (fun x i => ¬ ∃ j : N M, i = j ∧ IU4102.row R j.v x) :=
    ⟨M.empty,K,id,fun a => a,empty_matrix M,ml,wf,fun x _ => ev x⟩
  exact p.neg.congr (fun _ _ _ => by simp)

theorem list_presented {R X : M.obj} {Q : M.obj → N M → Prop} (p : Presented R X Q) :
    Presented R X (ListHolds Q) := by
  have a := p.pull (f:=fun v => look (lo v) (hi v)) (fun d => d.lo.look d.hi)
  refine (a.all_where (Rel:=fun w j => w = lo j ∧ hi j < lo w)
    (fun w j => (w.eq j.lo).and (j.hi.lt w.lo))).congr (fun x _ w => ?_)
  constructor
  · intro h j l
    simpa only [lo_cp,hi_cp] using h (cp w j) ⟨(lo_cp _ _).symm,by simpa only [hi_cp] using l⟩
  · rintro h j ⟨rfl,l⟩
    exact h _ l

theorem seen_presented {P : RawPlan M} {C R L C₀ E Q W T A₀ G K Z B F J Y p : M.obj}
    (basis : Refined P C R)
    (diagram : FixedDiagram M.omega P.a L C₀ E Q W T A₀ G K Z P.X B F J Y p P.O)
    (tw : IU4102.tower M.omega P.a L C₀ E Q) (lad : IU4102.ladder M.omega P.a L)
    (ha : IU4102.ord P.a) :
    Presented R P.X (Seen P R B E) := by
  have q := IU4101AllRankNOR.all_rank_original_eqv basis diagram tw lad ha
  exact ((row_presented P.X R).pull (f:=lo) (fun d => d.lo)).and
    (((list_presented q).pull (f:=fun v => lo (hi v)) (fun d => d.hi.lo)).and
      ((list_presented q.neg).pull (f:=fun v => hi (hi v)) (fun d => d.hi.hi)))

theorem schedule_code (P : RawPlan M) (L W : M.obj) {y : Γ → M.obj} {c : Γ → N M}
    (dy : V A y) (dc : Num A c) :
    Num A (fun a => scheduled P L W (y a) (c a)) := by
  let ds := requests_code P L W dy dc dc.lo
  let dr := lines_code P L W ds ds.lo
  let k := IU4101SortedDemandClosure.key P L
  have dk : MapCode k := IU4101SortedDemandClosure.key_code P L
  apply collect_code (@dk) dr
  apply Num.s
  exact Num.iter (s:=fun t i z => cp (k (look (unionLines P L W
      (requests P L W (y t) (c t) (lo (c t))) (lo (requests P L W (y t) (c t) (lo (c t))))) i)) z)
    (Num.const 0) dr.lo ((dk (dr.up.up.look (Num.norm (V.last A)).up)).cp (Num.norm (V.last A.up)))

/-- The resident match, signed Core cylinder, its ordered target roster,
the input observation, and the sign of a reserved old coordinate. -/
def frame (w c s v b : N M) := cp w (cp c (cp s (cp v b)))
def guardWord (t : N M) := lo (hi t)
def roster (t : N M) := lo (hi (hi t))
def observation (t : N M) := lo (hi (hi (hi t)))
def signBit (t : N M) := hi (hi (hi (hi t)))

def AgreesAt (P : RawPlan M) (L W x : M.obj) (w j b : N M) :=
  (b = 0 → PinnedTest P L W x w j true) ∧ (b ≠ 0 → PinnedTest P L W x w j false)

theorem agrees_code (P : RawPlan M) (L W : M.obj)
    {x : Γ → M.obj} {w j b : Γ → N M} (dx : V A x) (dw : Num A w) (dj : Num A j) (db : Num A b) :
    D A (fun t => AgreesAt P L W (x t) (w t) (j t) (b t)) :=
  ((db.eq (Num.const 0)).imp (pinned_code P L W true dx dw dj)).and
    ((db.eq (Num.const 0)).neg.imp (pinned_code P L W false dx dw dj))

def Checked (P : RawPlan M) (L W x : M.obj) (w c : N M) :=
  ∀ i : N M, i < lo c → look c i ≠ 0 →
    AgreesAt P L W x w (lo (pred (look c i))) (hi (pred (look c i)))

theorem checked_code (P : RawPlan M) (L W : M.obj)
    {x : Γ → M.obj} {w c : Γ → N M} (dx : V A x) (dw : Num A w) (dc : Num A c) :
    D A (fun t => Checked P L W (x t) (w t) (c t)) := by
  apply D.allN
  let i := Num.norm (V.last A)
  let a := dc.up.look i
  exact (i.lt dc.up.lo).imp (((a.eq (Num.const 0)).neg).imp
    (agrees_code P L W dx.up dw.up a.pred.lo a.pred.hi))

theorem agrees_sound {P : RawPlan M} {L W x V y : M.obj} {w j b : N M}
    (trees : AddressTrees M.omega P.a L W) (per : TreeAction M.omega P.a L W V)
    (hx : M.mem x P.X) (hy : M.mem y P.X) (com : Completes P.a P.I V w)
    (move : MovedDiagram M.omega P.a L W V x y)
    (proof : AgreesAt P L W x w j b) :
    IU4102.row P.O j.v y ↔ b = 0 := by
  by_cases h : b = 0
  · exact ⟨fun _ => h,fun _ => (pinned_test_sound trees per hx hy com move (proof.1 h)).mpr rfl⟩
  · exact ⟨fun f => Bool.noConfusion ((pinned_test_sound trees per hx hy com move (proof.2 h)).mp f),
      fun e => (h e).elim⟩

theorem checked_sound {P : RawPlan M} {L W x V y C R : M.obj} {w c : N M}
    (basis : Refined P C R) (trees : AddressTrees M.omega P.a L W)
    (per : TreeAction M.omega P.a L W V)
    (hx : M.mem x P.X) (hy : M.mem y P.X) (com : Completes P.a P.I V w)
    (move : MovedDiagram M.omega P.a L W V x y)
    (proof : Checked P L W x w c) : IU4102.row R c.v y := by
  apply (basis.rows c y).mpr
  refine ⟨hy,fun i il nz => (basis.signed_rows _ _).mpr ⟨hy,?_⟩⟩
  have h := agrees_sound trees per hx hy com move (proof i il nz)
  unfold signed
  split
  · exact h.mpr (by assumption)
  · exact fun f => by rename_i g; exact g (h.mp f)

def OrderedGuard (P : RawPlan M) (L W R : M.obj) (w c s : N M) :=
  (∃ y, IU4102.row R c.v y ∧ s = scheduled P L W y c) ∧
  ∀ i : N M, i < lo s → TargetUsed w (look s i)

theorem ordered_code (P : RawPlan M) (L W R : M.obj) {w c s : Γ → N M}
    (dw : Num A w) (dc : Num A c) (ds : Num A s) :
    D A (fun t => OrderedGuard P L W R (w t) (c t) (s t)) := by
  apply D.and
  · apply D.ex
    let y := V.last A
    exact (IU4101RawNameCircuit.row_code (V.const R) y dc.up).and
      (ds.up.eq (schedule_code P L W y dc.up))
  apply D.allN
  let i := Num.norm (V.last A)
  exact (i.lt ds.up.lo).imp (target_used_code dw.up (ds.up.look i))

theorem ordered_guard_spec {P : RawPlan M} {L W R : M.obj} {w c s : N M}
    (trees : AddressTrees M.omega P.a L W) (g : OrderedGuard P L W R w c s) :
    (∃ y, IU4102.row R c.v y ∧ ∀ j a : N M, j < lo c →
      Member (demandRow P L W y c j) a → TargetUsed w a) ∧
    ∀ i : N M, i < lo s → active P (lo (look s i)) ∧
      ∀ u : M.obj, M.mem u P.a → ∀ n h b : N M, active P h →
        IU4102.rel L u n.v (rank P.I h) →
        DescendsThrough L W u (rank P.I h) n b (rank P.I (lo (look s i))) (hi (look s i)) →
        look s i = cp h b ∨ ∃ j : N M, j < i ∧ look s j = cp h b := by
  obtain ⟨⟨y,hy,rfl⟩,use⟩ := g
  obtain ⟨sub,act,before⟩ := actual_guard_schedule (y:=y) trees trees.height c
  refine ⟨⟨y,hy,?_⟩,fun i hi => ⟨act i hi,before i hi⟩⟩
  intro j a hj h
  obtain ⟨k,hk,eq⟩ := sub j a hj h
  exact eq ▸ use k hk

end IU4101Fusion
