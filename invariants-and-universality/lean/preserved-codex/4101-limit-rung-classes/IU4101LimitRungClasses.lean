import IU4101LimitSemanticSplice

open IU16410 IU823FO IU4101ADRecoding IU4101PhysicalTopology IU4101ChartLift
open IU4101SemanticSuccessor IU4101EarlySemanticChain IU4101LimitLocation IU4101LimitSemanticSplice
open IU4102.Native Classical
noncomputable section
namespace IU4101LimitRungClasses
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 30000000
set_option maxRecDepth 11000
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M

/-- Every element of any actual tower row already lies in the same
    bounded triple union of the internally coded row graph. -/
def rowCap (C : M.obj) := M.sUnion (M.sUnion (M.sUnion C))

theorem row_cap_mem {C r x : M.obj} (h : IU4102.row C r x) :
    M.mem x (rowCap C) := by
  obtain ⟨b,rb,hx⟩ := h
  apply (M.union_spec _ _).mpr
  refine ⟨b,?_,hx⟩
  apply (M.union_spec _ _).mpr
  refine ⟨M.pair r b,?_,(M.pair_spec _ _ _).mpr (.inr rfl)⟩
  apply (M.union_spec _ _).mpr
  exact ⟨M.ordered r b,(val_iff _ _ _).mp rb,(M.pair_spec _ _ _).mpr (.inr rfl)⟩

theorem rel_code {E : M.obj} {r x y : Γ → M.obj}
    (dr : V A r) (dx : V A x) (dy : V A y) :
    IU823FO.D A (fun a => IU4102.rel E (r a) (x a) (y a)) := by
  let e := V.last A
  have k : IU823FO.D A (fun a => ∃ b, M.atPair E (r a) b ∧ M.atPair b (x a) (y a)) :=
    IU823FO.D.ex (((dr.up.ord e).mem (V.const E)).and ((dx.up.ord dy.up).mem e))
  exact k.congr (fun a => ⟨fun ⟨b,h,h'⟩ => ⟨b,(val_iff _ _ _).mpr h,(val_iff _ _ _).mpr h'⟩,
    fun ⟨b,h,h'⟩ => ⟨b,(val_iff _ _ _).mp h,(val_iff _ _ _).mp h'⟩⟩)

def classAt (C E r x : M.obj) :=
  IU311Internal.cut M (rowCap C) (IU4102.rel E r x)

theorem class_at_code (C E : M.obj) {r x : Γ → M.obj} (dr : V A r) (dx : V A x) :
    V A (fun a => classAt C E (r a) (x a)) :=
  IU311Internal.vCut (V.const (rowCap C)) (rel_code (E:=E) dr.up dx.up (V.last A))

theorem class_at_mem (C E r x y : M.obj) :
    M.mem y (classAt C E r x) ↔ M.mem y (rowCap C) ∧ IU4102.rel E r x y := by
  unfold classAt
  exact IU311Internal.mem_cut _ (rel_code (E:=E) (V.const r) (V.const x) (V.root M)) y

theorem class_at_eq {P : RawPlan M} {L C E Q r x y : M.obj}
    (tw : IU4102.tower M.omega P.a L C E Q) (lad : IU4102.ladder M.omega P.a L) (ha : IU4102.ord P.a)
    (ra : M.mem r P.a) (cx : IU4102.row C r x) :
    classAt C E r x = classAt C E r y ↔ IU4102.rel E r x y := by
  have er := IU4101.towerEquiv P.H tw lad ha (.inl ra)
  constructor
  · intro e
    have s := (class_at_mem C E r x x).mpr ⟨row_cap_mem cx,er.1 _ cx⟩
    exact er.2.1 _ _ ((class_at_mem C E r y x).mp (e ▸ s)).2
  · intro h
    exact M.ext _ _ fun z => (class_at_mem C E r x z).trans
      ((and_congr Iff.rfl ⟨fun xz => er.2.2 _ _ _ (er.2.1 _ _ h) xz,
        fun yz => er.2.2 _ _ _ h yz⟩).trans (class_at_mem C E r y z).symm)

def evaluated (B r D : M.obj) (k : N M) :=
  read M (read M (read M B D) r) k.v

theorem evaluated_code (B : M.obj) {r D : Γ → M.obj} {k : Γ → N M}
    (dr : V A r) (dd : V A D) (dk : Num A k) :
    V A (fun a => evaluated B (r a) (D a) (k a)) :=
  (((V.const B).rd dd).rd dr).rd dk.v

/-- One actual uniform semantic inlet at every rung of the fixed tower.
    The value is its exact equivalence class in the original E-row, not
    an arbitrary choice of a representative or an asserted Borel code. -/
def actualRungs (L C E B u : M.obj) : RungValues M where
  cap := M.power (rowCap C)
  value := fun D n k => classAt C E (rung L u n) (evaluated B (rung L u n) D k)
  bounded := fun D n k => (M.power_spec _ _).mpr
    (fun y h => ((class_at_mem C E (rung L u n) (evaluated B (rung L u n) D k) y).mp h).1)
  internal := fun dD dn dk => class_at_code C E (rung_code L u dn) (evaluated_code B (rung_code L u dn) dD dk)

theorem actual_rungs_correct {P : RawPlan M} {L C E Q W T A G K M' B F' S Y p u : M.obj}
    (diagram : FixedDiagram M.omega P.a L C E Q W T A G K M' P.X B F' S Y p P.O)
    (tw : IU4102.tower M.omega P.a L C E Q) (lad : IU4102.ladder M.omega P.a L) (ha : IU4102.ord P.a)
    (ua : M.mem u P.a) :
    RungCorrect (actualRungs L C E B u) B E L u := by
  intro n r nr D U J J' f t v w vf wt k l
  let bank := diagram.toFixedBank
  have left := ((bank.eval _ _).mp v).2
  have right := ((bank.eval _ _).mp w).2
  have ra := ha.1 u ua r (ladderRankBelow lad nr)
  have fr := (left.2 _ _ ra vf).choose_spec.2.1
  have cx := (IU4103.typed fr (legal_read_old fr k.ok)).2
  change _ ↔ classAt C E (rung L u n) (evaluated B (rung L u n) D k) =
    classAt C E (rung L u n) (evaluated B (rung L u n) U l)
  rw [rung_read lad nr]
  unfold evaluated
  rw [read_old bank.family v,read_old bank.family w,read_old left.1 vf,read_old right.1 wt]
  exact (class_at_eq tw lad ha ra cx).symm

/-- The actual fixed evaluator of a nonzero limit has one coherent
    model-coded semantic value along every original addressed raw path,
    with no externally supplied rung family. This is not a claim that
    the raw-to-value graph is Borel in the original basis. -/
theorem actual_coded_limit_compare {P : RawPlan M}
    {L C E Q W T A G K M' B F' S Y p u : M.obj}
    (diagram : FixedDiagram M.omega P.a L C E Q W T A G K M' P.X B F' S Y p P.O)
    (tw : IU4102.tower M.omega P.a L C E Q) (lad : IU4102.ladder M.omega P.a L) (ha : IU4102.ord P.a)
    (ua : M.mem u P.a) (lu : IU4102.lim u) :
    Compare (limitBank (actualRungs L C E B u) L W u) B E u :=
  actual_limit_splice diagram tw lad ha ua lu _ (actual_rungs_correct diagram tw lad ha ua)

end IU4101LimitRungClasses
