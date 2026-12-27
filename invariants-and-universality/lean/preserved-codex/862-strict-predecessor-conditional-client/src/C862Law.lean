import C862Quotient

/-! Transport the completed equation for an arbitrary probability in §8.5.1
to the native positive-rational cut law. The null-set calculations below
use the graph round trip for *all* probabilities, including atomic ones. -/
open IU16410 IU823FO IU882 Classical
noncomputable section
namespace IU862.Client
open IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw
open IU862.Native.Bridge IU851.Join
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

def nativeLaw (M : Model.{u}) (μ : M.obj) := positiveLaw M (recode M μ)

theorem native_probability {μ : M.obj} (p : IU851.BorelProb M μ) :
    BorelProbability M (nativeLaw M μ) :=
  positive_probability (prob_encode p)

theorem native_null {μ A : M.obj} (p : IU851.BorelProb M μ) (a : IU851.Borel M A) :
    read M μ A = M.empty ↔ read M (nativeLaw M μ) A = M.empty := by
  have t := withPairs_null (native_probability p) a
  unfold nativeLaw at t ⊢
  rw [pair_restore (prob_encode p)] at t
  exact (null_transport p _ a).trans t

theorem full_complement {μ A : M.obj} (m : BorelProbability M μ)
    (a : M.mem A (ActualBorel M)) (v : read M μ A = M.empty) :
    read M μ (ClopenDiff M (C M) A) = CutOne M := by
  have b := (actualBorel_sigma M).2.2.1 _ a
  have h := probability_complement_sum m a
  rw [v,cutAdd_comm (numerical_zero M) (m.1.2 _ b),cut_add_zero (m.1.2 _ b)] at h
  exact h

theorem native_row {W q μ : M.obj} (w : Ultra M (Deg M) W) (e : ProjectsDegree M q)
    (p : IU851.BorelProb M μ) (law : IU851.CoversSmall M (Deg M) q W μ) :
    RowRepresentsDegreeLaw M (nativeLaw M μ) W := by
  have m := native_probability p
  intro A s
  constructor
  · intro a
    have no : ¬ M.mem (IU851.compl M (Deg M) A) W := by
      intro b
      obtain ⟨x,u,v⟩ := IU851.choices (ultra851 w) a b
      exact ((IU851.mem_compl _ _ _).mp v).2 u
    obtain ⟨Z,z,v,t⟩ := law _ (fun _ u => ((IU851.mem_compl _ _ _).mp u).1) no
    have k := (actual_borel _).mpr z
    refine ⟨_,(actualBorel_sigma M).2.2.1 _ k,
      full_complement m k ((native_null p z).mp v),fun x h => ?_⟩
    apply byContradiction
    intro miss
    apply ((clopenDiff_spec _ _ _).mp h).2
    apply t
    rw [IU851.mem_pre,e.2,IU851.mem_compl]
    exact ⟨(C_spec _).mpr ⟨x,rfl⟩,(deg_spec _).mpr ⟨x,rfl⟩,miss⟩
  rintro ⟨B,b,v,h⟩
  apply byContradiction
  intro miss
  obtain ⟨Z,z,k,t⟩ := law A s miss
  have sub : M.sub B Z := by
    intro y hy
    obtain ⟨x,rfl⟩ := (C_spec _).mp (((actualBorel_spec _).mp b).1 y hy)
    apply t
    rw [IU851.mem_pre,e.2]
    exact ⟨(C_spec _).mpr ⟨x,rfl⟩,h x hy⟩
  have l := probability_mono m b ((actual_borel _).mpr z) sub
  rw [v,(native_null p z).mp k] at l
  exact zero_cut_ne_one M (M.ext _ _ fun i => ⟨fun u => (M.empty_spec i u).elim,l i⟩)

/-- The representation receiver takes literal coin commutation, without a
sampler, a prescribed probability, or an extra representation input. -/
theorem representation_from_commutation {W : M.obj} (ad : AD M)
    (w : Ultra M (Deg M) W) (c : IU851.Commutes M (Deg M) W) :
    ∃ μ, BorelProbability M μ ∧ RowRepresentsDegreeLaw M μ W := by
  obtain ⟨q,e⟩ := degree_graph M
  have u := ultra851 w
  have r := (IU851.printed_representation_8_5_1 M ad _ q W e.1 (fibre_indices e) u).mp c
  obtain ⟨μ,p,a⟩ := (IU851.representation_iff_covers e.1 u).mp r
  exact ⟨_,native_probability p,native_row w e p a⟩

end IU862.Client
end
