import IU862LiftCut

/-! Literal native cylinder generators and the lifted values of arbitrary
Borel probability graphs. The decomposition enumerates all pairs of
internal lengths and word codes. A word whose cylinder is not contained
in the open set contributes the empty set. -/
open IU16410 IU823FO IU882 Classical
noncomputable section
namespace IU862.Native.Bridge
open IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 4200000
set_option maxRecDepth 6000

local infixl:70 " *ₘ " => times
local infixl:65 " +ₘ " => plus


def openPart (M : Model.{u}) (E : M.obj) (i : N M) :=
  if M.sub (TapeCylinder M (lo i) (WordTape (hi i))) E
  then TapeCylinder M (lo i) (WordTape (hi i)) else M.empty

def openParts (M : Model.{u}) (E : M.obj) :=
  InternalGraph M M.omega (fun i => openPart M E (asN M i))

theorem openParts_graph (E : M.obj) :
    GraphOn M M.omega (openParts M E) (fun i => openPart M E (asN M i)) := by
  let i := Num.norm (V.root M)
  have t := rvTapeCylinder i.lo (rvWordTape i.hi)
  exact internal_graph_spec (V.ite (dSub t (V.const E)) t (V.const _))

theorem openParts_read (E : M.obj) (i : N M) :
    IU823FO.read M (openParts M E) i.v = openPart M E i := by
  rw [at_read (openParts_graph E) i.ok, asN_v]

theorem openParts_union {E : M.obj} (o : ModelOpen M E) :
    RosterUnion M (openParts M E) = E := by
  apply M.ext
  intro p
  rw [rosterUnion_spec]
  constructor
  · rintro ⟨_,i,hi⟩
    rw [openParts_read,openPart] at hi
    split at hi
    · rename_i h
      exact h _ hi
    · exact (M.empty_spec _ hi).elim
  · intro hp
    have cp' := o.1 _ hp
    obtain ⟨x,rfl⟩ := (C_spec _).mp cp'
    obtain ⟨n,hn⟩ := o.2 x hp
    let j := IU821FO.Cyl x n
    have pre : TapePrefix M n x (WordTape j) := IU821FO.agreeCyl (wordTape_in j)
    have inc : M.sub (TapeCylinder M n (WordTape j)) E := by
      intro z hz
      obtain ⟨cz,t⟩ := (tapeCylinder_spec _ _ _).mp hz
      obtain ⟨y,rfl⟩ := (C_spec _).mp cz
      rw [view_eq] at t
      exact hn _ (fun k l => (pre k l).trans (t k l))
    refine ⟨cp',cp n j,?_⟩
    rw [openParts_read,openPart,lo_cp,hi_cp,ite_eq_left inc,tapeCylinder_spec,view_eq]
    exact ⟨cp',fun k l => (pre k l).symm⟩

theorem sigma_empty {D : M.obj} (s : ModelSigma M D) : M.mem M.empty D := by
  have e : ClopenDiff M (IU882.C M) (IU882.C M) = M.empty := by
    apply M.ext
    intro x
    rw [clopenDiff_spec]
    exact iff_of_false (fun h => h.2 h.1) (M.empty_spec _)
  exact e ▸ s.2.2.1 _ s.2.1

theorem openParts_maps {D : M.obj} (s : ModelSigma M D)
    (c : ∀ (n : N M) (x : Real M), M.mem (TapeCylinder M n x) D) (E : M.obj) :
    Maps M M.omega D (openParts M E) := by
  apply maps_of_graph (openParts_graph E)
  intro i _
  unfold openPart
  split
  · exact c _ _
  · exact sigma_empty s

theorem openSigma_of_cylinders {D : M.obj} (s : ModelSigma M D)
    (c : ∀ (n : N M) (x : Real M), M.mem (TapeCylinder M n x) D) :
    OpenSigma M D := by
  refine ⟨s,fun E o => ?_⟩
  exact openParts_union o ▸ s.2.2.2 _ (openParts_maps s c E)

theorem native_borel_cylinder (n : N M) (x : Real M) :
    M.mem (TapeCylinder M n x) (ActualBorel M) := by
  obtain ⟨e,_,p⟩ := tapeCylinder_clopen n x
  exact actualBorel_open ⟨e,tapeLocal_open p⟩

theorem actualBorel_cyl_iff (A : M.obj) :
    M.mem A (ActualBorel M) ↔
      ∀ D, ModelSigma M D → (∀ (n : N M) (x : Real M), M.mem (TapeCylinder M n x) D) →
        M.mem A D := by
  exact ⟨fun h D s c => ((actualBorel_spec _).mp h).2 D (openSigma_of_cylinders s c),
    fun h => h _ (actualBorel_sigma M) native_borel_cylinder⟩

open IU822Internal IU822Internal.DiagProb

theorem liftCut_value {μ A : M.obj} (m : BorelProbability M μ)
    (a : M.mem A (ActualBorel M)) :
    unitCut (liftCut M (IU823FO.read M μ A)) :=
  liftCut_unit (m.1.2 _ a) (probability_cut_bounded m a)

theorem liftCut_roster {μ G F ν : M.obj} (m : BorelProbability M μ)
    (g : Maps M M.omega (ActualBorel M) G) (d : DisjointRoster M G)
    (ev : ∀ n : N M, ∃ A, app F n.v A ∧
      app ν A (liftCut M (IU823FO.read M μ (IU823FO.read M G n.v)))) :
    ∃ S, partialSums ν F S ∧ ∀ x y, fraction x y →
      (app (liftCut M (IU823FO.read M μ (RosterUnion M G))) x y ↔
        ∃ i p, nat i ∧ app S i p ∧ app p x y) := by
  have e := m.2.2.2 G g d
  have b := probability_cut_bounded m ((actualBorel_sigma M).2.2.2 G g)
  rw [e] at b ⊢
  apply liftCut_series (probability_values_maps m g) b
  intro n
  rw [values_read]
  exact ev n

end IU862.Native.Bridge
end
