import IU881PrefixTests
open IU16410 IU823FO Classical
noncomputable section
namespace IU881.Freeze
open IU821FO IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw IU862.Native.Bridge
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 6200000
set_option maxRecDepth 6400
variable {G B μ ν E X Y Z F L R T U H : M.obj} {p x : Real M} {a n w k : N M} {Dset : M.obj}
         {Γ : Type u} {A : Ctx M Γ} {i j : Γ → N M} {y : Γ → Real M} {f g : Γ → M.obj}
variable (d : HistoryData M) {b : N M}

/-- Both tables live in the model. The rails on the input table have
a disjoint decomposition by the actual finite prefix and a name test. -/
def bitTables :=
  (∀ raw, Maps M (IU882.C M) (wordRows M (wordRows M (NumberCuts M))) (bitGraph d raw) ∧
    (∀ (x : Real M) (n b : N M),
      read M (read M (read M (bitGraph d raw) x.v) n.v) b.v = bitEntry d raw x n b) ∧
    ∀ n b, Maps M M.omega (ActualBorel M) (railRoster d raw n b) ∧
      ∀ q : QPos M, read M (railRoster d raw n b) (qCode q) =
        tapeSet M (fun x => cutHas (bitEntry d raw x n b) q)) ∧
  (∀ a b, CutRails M (nextCut d a b) ∧ CutRails M (pulledBit d a b) ∧ CutRails M (realised d a b)) ∧
  (∀ a b y, M.sub (nextCut d a b y) (CutOne M) ∧
    (¬ M.mem y.v (lawfulSet d) ∨ historyQ d a y = M.empty → nextCut d a b y = defaultBit b)) ∧
  (∀ a y, CutAdd M (nextCut d a 0 y) (nextCut d a 1 y) = CutOne M) ∧
  (∀ n x, CutAdd M (realised d n 0 x) (realised d n 1 x) = CutOne M) ∧
  ∀ n b q, wordTable M (ActualBorel M) (prefixTest d n b q) ∧
    DisjointRoster M (wordGraph M (prefixTest d n b q)) ∧
    RosterUnion M (wordGraph M (prefixTest d n b q)) =
      tapeSet M (fun x => cutHas (realised d n b x) q)

theorem bit_tables : bitTables d :=
  ⟨fun raw => ⟨(bit_graph d raw).1,(bit_graph d raw).2,rail_roster d raw⟩,
    fun i j => ⟨next_rails d i j,pulled_bit_rails d i j,realised_rails d i j⟩,
    fun a b y => ⟨next_bound d a b y,next_default d a b y⟩,
    next_one d,fun n x => next_one d (Cyl x n) (observes d x),
    fun n b q => ⟨prefix_test_table d n b q,prefix_test_disjoint d n b q,prefix_test_union d n b q⟩⟩

/-- All histories share these two sets. This includes the zero-density
case of the multiplication identity, even on names with null histories. -/
def historySets :=
  BorelProbability M (observedMass d) ∧
  (∀ E, M.mem E (ActualBorel M) → read M (observedMass d) E = read M d.μ (obsPull M d.G d.B E)) ∧
  M.mem (lawfulSet d) (ActualBorel M) ∧ read M (observedMass d) (lawfulSet d) = CutOne M ∧
  (∀ y : Real M, M.mem y.v (lawfulSet d) → ∀ n a, Level n a →
    forkAt d a y ∧ ∀ b, b = 0 ∨ b = 1 →
      M.sub (historyQ d (extend a b) y) (historyQ d a y) ∧
      CutMul M (historyQ d a y) (nextCut d a b y) = historyQ d (extend a b) y ∧
      (historyQ d a y ≠ M.empty → nextCut d a b y =
        ratio M (historyQ d a y) (historyQ d (extend a b) y)) ∧
      (historyQ d a y = M.empty →
        historyQ d (extend a b) y = M.empty ∧ nextCut d a b y = defaultBit b)) ∧
  Maps M M.omega (ActualBorel M) (historyBank d) ∧
  (∀ i : N M, read M (historyBank d) i.v = historyEvent d i (zeroNames d i) ∧
    read M d.μ (historyEvent d i (zeroNames d i)) = M.empty) ∧
  M.mem (RosterUnion M (historyBank d)) (ActualBorel M) ∧
  read M d.μ (RosterUnion M (historyBank d)) = M.empty ∧
  M.mem (goodInputs d) (ActualBorel M) ∧ read M d.μ (goodInputs d) = CutOne M ∧
  ∀ x : Real M, M.mem x.v (goodInputs d) → M.mem (observes d x).v (lawfulSet d) ∧
    (∀ i, M.mem x.v (inputCell M i) → historyQ d i (observes d x) ≠ M.empty) ∧
    ∀ n, historyQ d (Cyl x n) (observes d x) ≠ M.empty ∧
      ∀ b, b = 0 ∨ b = 1 → realised d n b x =
        ratio M (historyQ d (Cyl x n) (observes d x)) (historyQ d (extend (Cyl x n) b) (observes d x))

theorem history_sets (r : ∀ a, borelReadback (atWord d a)) : historySets d := by
  obtain ⟨l,v,u,z⟩ := bank_null d r
  obtain ⟨h,o⟩ := good_full d r
  refine ⟨observed_law d,fun _ => observed_read d,(lawful_test d).borel,lawful_full d,
    fun y g n a w => ⟨lawful_split d g w,fun b k => ?_⟩,l,
    fun i => ⟨v i,zero_marked d i (r i)⟩,u,z,h,o,fun x t => ?_⟩
  · have pair := child_pair d g w k
    exact ⟨pair.2.2.2.1,next_product d g w k,next_positive d g w k,
      fun e => ⟨(ratio_zero pair e).1,next_default d a b y (.inr e)⟩⟩
  obtain ⟨c,f⟩ := good_history d r t
  refine ⟨c,f,fun n => ?_⟩
  have p := f (Cyl x n) (by
    rw [inputCell_spec,view_eq]
    exact ⟨(M.power_spec _ _).mpr x.sub,own _ _⟩)
  exact ⟨p,fun _ k => next_positive d c (n:=n) ⟨x,rfl⟩ k p⟩

def historyTests :=
  ∀ n a, Level n a → ∀ b, b = 0 ∨ b = 1 → ∀ E, M.mem E (ActualBorel M) →
    M.mem (historyEvent d a E) (ActualBorel M) ∧
    (∀ x : Real M, M.mem x.v (historyEvent d (extend a b) E) ↔
      M.mem x.v (historyEvent d a E) ∧ b = bit x n) ∧
    codedLayers (pulledBit d a b) d.μ (historyEvent d a E) ∧
    bitIntegralTest d (pulledBit d a b) a b E ∧
    codedLayers (realised d n b) d.μ (historyEvent d a E) ∧
    bitIntegralTest d (realised d n b) a b E

theorem history_tests (r : ∀ a, borelReadback (atWord d a)) : historyTests d := by
  intro n a h b k E u
  have v := history_borel d a u
  exact ⟨v,child_event d h k E,
    coded_layers (pulled_bit_rails d a b) (fun _ => next_bound d _ _ _) (fair_law d.m) v,
    fixed_history_integral d r h k u,
    coded_layers (realised_rails d n b) (fun _ => next_bound d _ _ _) (fair_law d.m) v,
    actual_history_integral d r h k u⟩

def historyNextBit := bitTables d ∧ historySets d ∧ historyTests d

/-- Conditional bit probabilities for the original observation and raw history. -/
theorem observation_history_next_bit (ad : AD M) (e : obstructs p G B) :
    ∃! μ, ∃ m : NativeFair M μ, historyNextBit (M:=M) ⟨G,B,μ,p,m,e⟩ := by
  obtain ⟨μ,⟨m,r⟩,_⟩ := observation_borel_integral_readback ad e
  let t : HistoryData M := ⟨G,B,μ,p,m,e⟩
  exact ⟨μ,⟨m,bit_tables t,history_sets t r,history_tests t r⟩,
    fun _ h => native_fair_unique h.choose m⟩

end IU881.Freeze
