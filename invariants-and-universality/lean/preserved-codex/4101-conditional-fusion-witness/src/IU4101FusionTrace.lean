import IU4101FusionWindows
import IU4101CanonicalUpperBorel

open IU4101NumericBorelTrace IU4101CanonicalUpperBorel IU4101FiniteTreeExtension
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

/-- F is the original source presentation graph (before moving any
slots). U is the actual bank of open rows in the chosen Core. -/
structure Context (M : Model.{u}) where
  P : RawPlan M
  L : M.obj
  W : M.obj
  R : M.obj
  B : M.obj
  E : M.obj
  F : M.obj
  U : M.obj

variable (e : Context M)

def CoreTime (i : N M) := lo (lo i) = 0 ∧ hi (lo i) = 0
def ReadTime (i : N M) := lo (lo i) = 0 ∧ hi (lo i) ≠ 0
def Forth (i : N M) := lo (lo i) ≠ 0 ∧ hi (lo i) = 0
def Back (i : N M) := lo (lo i) ≠ 0 ∧ hi (lo i) ≠ 0

def coreAt (j : N M) := cp (cp 0 0) j
def readAt (j : N M) := cp (cp 0 1) j
def forthAt (j : N M) := cp (cp 1 0) j
def backAt (j : N M) := cp (cp 1 1) j

def GuardHit (i c : N M) :=
  ∀ y, IU4102.row e.R c.v y → M.mem y (read M e.U i.v)

theorem guard_hit_code {i c : Γ → N M} (di : Num A i) (dc : Num A c) :
    D A (fun t => GuardHit e (i t) (c t)) := by
  apply D.all
  let y := V.last A
  exact (IU4101RawNameCircuit.row_code (V.const e.R) y dc.up).imp
    (y.mem ((V.const e.U).rd di.up.v))

/-- A local signed certificate is checked on the explicit finite
observation stored in this candidate. There is no choice of a point
of the target, of an infinite matching or of a strategy in the state. -/
def Tests (i t : N M) :=
  (CoreTime i → GuardHit e (hi i) (guardWord t) ∧
    OrderedGuard e.P e.L e.W e.R (lo t) (guardWord t) (roster t)) ∧
  (Forth i → active e.P (lo (hi i)) → ∃ j, Meets (lo t) (hi i) j) ∧
  (Back i → active e.P (lo (hi i)) → TargetUsed (lo t) (hi i)) ∧
  ∀ d, M.mem d e.P.X → Seen e.P e.R e.B e.E d (observation t) →
    ∀ x, IU4102.val e.F d x →
      (CoreTime i → Checked e.P e.L e.W x (lo t) (guardWord t)) ∧
      (ReadTime i → AgreesAt e.P e.L e.W x (lo t) (hi i) (signBit t))

theorem tests_code {i t : Γ → N M} (di : Num A i) (dt : Num A t) :
    D A (fun a => Tests e (i a) (t a)) := by
  let p := di.lo.lo.eq (Num.const 0)
  let q := di.lo.hi.eq (Num.const 0)
  apply D.and ((p.and q).imp
    ((guard_hit_code e di.hi dt.hi.lo).and
      (ordered_code e.P e.L e.W e.R dt.lo dt.hi.lo dt.hi.hi.lo)))
  apply D.and ((p.neg.and q).imp ((active_code e.P di.hi.lo).imp
    (D.exN (meets_code dt.up.lo di.up.hi (Num.norm (V.last A))))))
  apply D.and ((p.neg.and q.neg).imp ((active_code e.P di.hi.lo).imp
    (target_used_code dt.lo di.hi)))
  apply D.all
  let d := V.last A
  apply D.imp (d.mem (V.const e.P.X))
  apply D.imp (seen_code e.P e.R e.B e.E d dt.up.hi.hi.hi.lo)
  apply D.all
  let x := V.last A.up
  apply D.imp (val_code' (V.const e.F) d.up x)
  exact ((p.up.up.and q.up.up).imp
    (checked_code e.P e.L e.W x dt.up.up.lo dt.up.up.hi.lo)).and
    ((p.up.up.and q.up.up.neg).imp
      (agrees_code e.P e.L e.W x dt.up.up.lo di.up.up.hi dt.up.up.hi.hi.hi.hi))

def Static (i w t : N M) :=
  Pre w (lo t) ∧ lo w < lo (lo t) ∧ ClosedShape e.P e.L e.W (lo t) ∧ Tests e i t

theorem static_code {i w t : Γ → N M} (di : Num A i) (dw : Num A w) (dt : Num A t) :
    D A (fun a => Static e (i a) (w a) (t a)) :=
  (D.pre dw dt.lo).and ((dw.lo.lt dt.lo.lo).and
    ((closed_shape_code e.P e.L e.W dt.lo).and (tests_code e di dt)))

def LegalAt (d : M.obj) (i w t : N M) :=
  Static e i w t ∧ Seen e.P e.R e.B e.E d (observation t)

theorem legal_code {d : Γ → M.obj} {i w t : Γ → N M}
    (dd : V A d) (di : Num A i) (dw : Num A w) (dt : Num A t) :
    D A (fun a => LegalAt e (d a) (i a) (w a) (t a)) :=
  (static_code e di dw dt).and (seen_code e.P e.R e.B e.E dd dt.hi.hi.hi.lo)

/-- Only a single finite extension for one demand. In particular a
local producer has to justify the input observation on which its
literal PinnedTests are valid, not merely a favorable trial move. -/
def Local :=
  ∀ d, M.mem d e.P.X → ∀ i w : N M, ClosedShape e.P e.L e.W w →
    ∃ t, LegalAt e d i w t

def choose (d : M.obj) (i a : N M) :=
  pick 0 (TraceP.Least (LegalAt e d i (lo a)))

theorem choose_code {d : Γ → M.obj} {i a : Γ → N M} (dd : V A d) (di : Num A i) (da : Num A a) :
    Num A (fun z => choose e (d z) (i z) (a z)) := by
  apply Num.pick
  let t := Num.norm (V.last A)
  apply D.and (legal_code e dd.up di.up da.up.lo t)
  apply D.allN
  let r := Num.norm (V.last A.up)
  exact (r.lt t.up).imp (legal_code e dd.up.up di.up.up da.up.up.lo r).neg

theorem least_step {d : M.obj} (hd : M.mem d e.P.X) (loc : Local e) (i a : N M)
    (cl : ClosedShape e.P e.L e.W (lo a)) :
    TraceP.Least (LegalAt e d i (lo a)) (choose e d i a) := by
  obtain ⟨k,h⟩ := TraceP.least_exists
    (legal_code e (V.const d) (Num.const i) (Num.const (lo a)) (Num.norm (V.root M)))
    (loc d hd i (lo a) cl)
  have eq : choose e d i a = k :=
    pick_spec (p:=TraceP.Least (LegalAt e d i (lo a))) h
      (fun _ v => anti (TraceP.Least.le v h.1) (TraceP.Least.le h v.1))
  rwa [eq]

def initial (M : Model.{u}) := frame (tab 0 (fun _ => 0)) 0 0 0 (0 : N M)
def run (d : M.obj) := iter (initial M) (choose e d)
def matchesAt (d : M.obj) (n : N M) := lo (run e d n)

theorem step_inside (d : M.obj) : Step (choose e d) := fun di da => choose_code e (V.const d) di da

theorem run_code {d : Γ → M.obj} {n : Γ → N M} (dd : V A d) (dn : Num A n) :
    Num A (fun t => run e (d t) (n t)) :=
  Num.iter (s:=fun t => choose e (d t)) (Num.const (initial M)) dn
    (choose_code e dd.up.up (Num.norm (V.last A)).up (Num.norm (V.last A.up)))

theorem inside_matches (d : M.obj) : Inside (matchesAt e d) :=
  graph_exists (run_code e (V.const d) (Num.norm (V.root M))).lo

theorem initial_closed : ClosedShape e.P e.L e.W (lo (initial M)) := by
  have none (p q : N M) (h : Meets (lo (initial M)) p q) : False := by
    obtain ⟨i,ih,_⟩ := h
    simp only [initial,frame,lo_cp,lo_tab] at ih
    exact lt0 i ih
  exact ⟨⟨fun i j _ _ a => (none i j a).elim,fun i j a => (none i j a).elim,
    fun i j _ _ a => (none i j a).elim⟩,fun i j a => (none i j a).elim,fun i j a => (none i j a).elim⟩

theorem stages (loc : Local e) {d : M.obj} (hd : M.mem d e.P.X) (n : N M) :
    TraceP.Least (LegalAt e d n (matchesAt e d n)) (run e d (S n)) := by
  have cl (k : N M) : ClosedShape e.P e.L e.W (matchesAt e d k) := by
    apply D.ind (r:=fun j => ClosedShape e.P e.L e.W (matchesAt e d j)) _ _ _ k
    · exact closed_shape_code e.P e.L e.W ((FnV.fixed (inside_matches e d)).call (Num.norm (V.root M)))
    · unfold matchesAt run
      rw [iter_zero _ (step_inside e d)]
      exact initial_closed e
    · intro j h
      unfold matchesAt run
      rw [iter_succ _ (step_inside e d)]
      exact (least_step e hd loc j (run e d j) h).1.1.2.2.1
  unfold run
  rw [iter_succ _ (step_inside e d)]
  exact least_step e hd loc n (run e d n) (cl n)

def Input (d : M.obj) (q : N M) := LegalAt e d (lo (lo q)) (lo (hi (lo q))) (hi q)

theorem input_presented {C : M.obj} (basis : Refined e.P C e.R)
    (obs : Presented e.R e.P.X (Seen e.P e.R e.B e.E)) :
    Presented e.R e.P.X (Input e) := by
  have a := Presented.static e.P basis
    (B:=fun q => Static e (lo (lo q)) (lo (hi (lo q))) (hi q))
    (fun d => static_code e d.lo.lo d.lo.hi.lo d.hi)
  exact a.and (obs.pull (f:=fun q => observation (hi q)) (fun d => d.hi.hi.hi.hi.lo))

theorem run_presented {C : M.obj} (basis : Refined e.P C e.R)
    (obs : Presented e.R e.P.X (Seen e.P e.R e.B e.E)) :
    Presented e.R e.P.X (fun d q => hi (hi q) = run e d (lo (hi q))) := by
  have p : Presented e.R e.P.X (fun d q => hi q = choose e d (lo (lo q)) (hi (lo q))) := by
    refine (actual_choice e.P basis (input_presented e basis obs)).congr (fun d _ q => ?_)
    unfold Input
    simp only [lo_cp,hi_cp]
    exact choice_iff (legal_code e (V.const d) (Num.const _) (Num.const _) (Num.norm (V.root M))) _
  have st := p.pull (f:=fun q => cp (cp (lo (hi q)) (lo (hi (hi q)))) (hi (hi (hi q))))
    (fun a => (a.hi.lo.cp a.hi.hi.lo).cp a.hi.hi.hi)
  have init := Presented.static e.P basis (B:=fun j => hi j = initial M)
    (fun d => d.hi.eq (Num.const _))
  refine (trace_projection e.P basis init st).congr (fun d _ q => ?_)
  exact trace_correct d _ _ _ (initial M) (choose e d) (step_inside e d)
    (fun j => by simp) (fun i a b => by simp [sequenceIndex])

end IU4101Fusion
