import IU862LiftCutOpen
import IU862BitSets

/-! The prescribed native Borel probability is sent to the binary-function
presentation via pullback of sets and strict fraction cuts. Both its
function graph and all partial-sum graphs are membership objects. -/
open IU16410 IU823FO IU882 Classical
noncomputable section
namespace IU862.Native.Bridge
open IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 4200000
set_option maxRecDepth 6000


open IU822Internal IU822Internal.DiagProb

theorem lawLift_total {D : M.obj} (d : borelFamily D) : M.mem (bits M) D := by
  obtain ⟨A,a,c⟩ := d.1.2.1 _ _ (encode_binary (blank M)) (nat_iff.mpr (0 : N M).ok)
  have eq : A = bits M := by
    apply M.ext
    intro z
    rw [bits_spec,← mem_iff,c]
    exact and_iff_left_of_imp (fun _ _ h => (M.empty_spec _ h).elim)
  exact eq ▸ a

theorem lawLift_nil {D : M.obj} (d : borelFamily D) : M.mem M.empty D := by
  obtain ⟨A,a,c⟩ := d.1.2.2.1 _ (lawLift_total d)
  have eq : A = M.empty := by
    apply M.ext
    intro z
    rw [← mem_iff,c]
    exact iff_of_false (fun h => h.2 ((bits_spec z).mpr h.1)) (M.empty_spec z)
  exact eq ▸ a

theorem lawLift_pull_full (M : Model.{u}) : pull M (bits M) = IU882.C M := by
  apply M.ext
  intro x
  rw [pull_spec]
  exact and_iff_left ((bits_spec _).mpr (encode_binary _))

theorem lawLift_pull_empty (M : Model.{u}) : pull M M.empty = M.empty := by
  apply M.ext
  intro x
  rw [pull_spec]
  exact iff_of_false (fun h => M.empty_spec _ h.2) (M.empty_spec x)

def lawLiftRows (M : Model.{u}) (F : M.obj) :=
  InternalGraph M M.omega (fun i => pull M (IU823FO.read M F i))

theorem lawLiftRows_graph (F : M.obj) :
    GraphOn M M.omega (lawLiftRows M F) (fun i => pull M (IU823FO.read M F i)) :=
  internal_graph_spec (vPull ((V.const F).rd (V.root M)))

theorem lawLiftRows_read (F : M.obj) (n : N M) :
    IU823FO.read M (lawLiftRows M F) n.v = pull M (IU823FO.read M F n.v) :=
  at_read (lawLiftRows_graph F) n.ok

theorem lawLiftRows_maps {D F : M.obj} (d : borelFamily D)
    (bp : ∀ A : M.obj, borel A → M.mem (pull M A) (ActualBorel M))
    (f : Maps M M.omega D F) : Maps M M.omega (ActualBorel M) (lawLiftRows M F) :=
  maps_of_graph (lawLiftRows_graph F) (fun _ h => bp _ ((d.2 _).mp (f.2 _ h)))

theorem lawLiftRows_disjoint {D F : M.obj} (f : Maps M M.omega D F)
    (s : disjointSequence F) : DisjointRoster M (lawLiftRows M F) := by
  rintro i j l x ⟨a,b⟩
  rw [lawLiftRows_read,pull_spec] at a b
  exact s _ _ (nat_iff.mpr i.ok) (nat_iff.mpr j.ok) (fun e => ne_of_lt l (N.ext e))
    _ _ ((app_read f).mpr ⟨i.ok,rfl⟩) ((app_read f).mpr ⟨j.ok,rfl⟩) _ a.2 b.2

theorem lawLiftRows_union {D F A : M.obj} (f : Maps M M.omega D F)
    (u : unionOf F A) : RosterUnion M (lawLiftRows M F) = pull M A := by
  apply M.ext
  intro x
  rw [rosterUnion_spec,pull_spec]
  apply and_congr_right
  intro h
  rw [← mem_iff,u]
  constructor
  · rintro ⟨i,k⟩
    rw [lawLiftRows_read,pull_spec] at k
    exact ⟨i.v,_,nat_iff.mpr i.ok,(app_read f).mpr ⟨i.ok,rfl⟩,k.2⟩
  · rintro ⟨i,B,hi,hB,b⟩
    let j : N M := ⟨i,nat_iff.mp hi⟩
    rw [((app_read f).mp hB).2] at b
    refine ⟨j,?_⟩
    rw [lawLiftRows_read,pull_spec]
    exact ⟨h,b⟩

def lawLift (M : Model.{u}) (D μ : M.obj) :=
  InternalGraph M D (fun A => liftCut M (IU823FO.read M μ (pull M A)))

theorem lawLift_graph (D μ : M.obj) :
    GraphOn M D (lawLift M D μ) (fun A => liftCut M (IU823FO.read M μ (pull M A))) :=
  internal_graph_spec (vLiftCut ((V.const μ).rd (vPull (V.root M))))

theorem lawLift_maps (D μ : M.obj) :
    Maps M D (M.power (ProdObj M M.omega M.omega)) (lawLift M D μ) :=
  maps_of_graph (lawLift_graph D μ) (fun _ _ => liftCut_bound _)

theorem lawLift_app {D A : M.obj} (μ : M.obj) (a : M.mem A D) (z : M.obj) :
    app (lawLift M D μ) A z ↔ z = liftCut M (IU823FO.read M μ (pull M A)) := by
  rw [app_read (lawLift_maps _ _),and_iff_right a,at_read (lawLift_graph _ _) a]

theorem lawLift_normalized {μ D : M.obj} (m : BorelProbability M μ) (d : borelFamily D) :
    normalized (lawLift M D μ) := by
  refine ⟨bits M,liftCut M (CutOne M),M.empty,(1 : N M).v,bits_spec,?_,
    zero_iff.mpr rfl,succ_iff.mpr rfl,liftCut_one M,?_⟩
  · rw [lawLift_app μ (lawLift_total d),lawLift_pull_full,m.2.2.1]
  · rw [lawLift_app μ (lawLift_nil d),lawLift_pull_empty,m.2.1,liftCut_empty]

theorem lawLift_countable {μ D : M.obj} (m : BorelProbability M μ) (d : borelFamily D)
    (bp : ∀ A : M.obj, borel A → M.mem (pull M A) (ActualBorel M)) :
    countablyAdditive (lawLift M D μ) D := by
  intro F seq s
  obtain ⟨A,a,u⟩ := d.1.2.2.2 _ seq
  obtain ⟨w,how,graphF⟩ := seq
  rw [omega_iff] at how
  subst w
  have f := graph_iff.mp graphF
  have g := lawLiftRows_maps d bp f
  have dis := lawLiftRows_disjoint f s
  have links : ∀ n : N M, ∃ B, app F n.v B ∧ app (lawLift M D μ) B
      (liftCut M (IU823FO.read M μ (IU823FO.read M (lawLiftRows M F) n.v))) := by
    intro n
    refine ⟨_,(app_read f).mpr ⟨n.ok,rfl⟩,?_⟩
    rw [lawLiftRows_read, lawLift_app μ (f.2 _ n.ok)]
  obtain ⟨S,p,lim⟩ := liftCut_roster m g dis links
  rw [lawLiftRows_union f u] at lim
  exact ⟨A,_,S,u,(lawLift_app μ a _).mpr rfl,p,lim⟩

theorem lawLift_probability {μ D : M.obj} (m : BorelProbability M μ) (d : borelFamily D)
    (bp : ∀ A : M.obj, borel A → M.mem (pull M A) (ActualBorel M)) :
    borelProbability (lawLift M D μ) := by
  refine ⟨D,_,d,graph_iff.mpr (lawLift_maps _ _),?_,
    lawLift_normalized m d,lawLift_countable m d bp⟩
  intro A v a h
  rw [(lawLift_app μ a v).mp h]
  exact liftCut_value m (bp A ((d.2 A).mp a))

theorem lift_borel_probability {μ D : M.obj} (m : BorelProbability M μ) (d : borelFamily D)
    (bp : ∀ A : M.obj, borel A → M.mem (pull M A) (ActualBorel M)) :
    ∃ ν, borelProbability ν ∧
      ∀ A, borel A → app ν A (liftCut M (IU823FO.read M μ (pull M A))) :=
  ⟨lawLift M D μ,lawLift_probability m d bp,
    fun A h => (lawLift_app μ ((d.2 A).mpr h) _).mpr rfl⟩

/-- The exception to a conull statement is covered by an actual native
Borel null set. No Borel assumption on the conull set itself is needed. -/
theorem lawLift_conull {μ D E : M.obj} (m : BorelProbability M μ) (d : borelFamily D)
    (bp : ∀ A : M.obj, borel A → M.mem (pull M A) (ActualBorel M))
    (h : conull (lawLift M D μ) E) :
    ∃ Z : M.obj, M.mem Z (ActualBorel M) ∧ IU823FO.read M μ Z = M.empty ∧
      ∀ r : IU823FO.Real M, ¬ M.mem (encode r) E → M.mem r.v Z := by
  obtain ⟨_,B,o,b,ho,hb,cover⟩ := h
  have z := bp B b
  have val := (lawLift_app μ ((d.2 B).mpr b) _).mp hb
  have eq := (liftCut_zero_iff (m.1.2 _ z)).mp (val.symm.trans (zero_iff.mp ho))
  exact ⟨pull M B,z,eq,fun r hr => (pull_real _ _).mpr (cover _ (encode_binary r) hr)⟩

end IU862.Native.Bridge
end
