import IU851PositiveLaw
open IU823FO IU16410 Classical
noncomputable section
namespace IU851.Join
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000


open IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw
open IU862.Native.Bridge

theorem positive_cont {f G : M.obj} (p : ProviderProb M f)
    (g : IU882.Maps M M.omega (ActualBorel M) G) (x : M.obj) :
    M.mem x (read M f (RosterUnion M G)) ↔
      ∃ j : N M, M.mem x (read M f (PrefixUnion M G j)) := by
  let s := InternalGraph M M.omega (fun i => PrefixUnion M G (asN M i))
  have e : IU882.GraphOn M M.omega s (fun i => PrefixUnion M G (asN M i)) :=
    internal_graph_spec (vPrefixUnion (V.const G) (Num.norm (V.root M)))
  have w (j : N M) : read M s j.v = PrefixUnion M G j := by
    rw [IU882.at_read e j.ok,asN_v]
  have a : Seq M (Borel M) s := by
    refine ⟨?_,fun j => ?_⟩
    · exact (maps_of_graph (Y:=ActualBorel M) e (fun _ _ => prefixUnion_borel g _)).1
    rw [w]
    exact (actual_borel _).mp (prefixUnion_borel g j)
  have i : Increasing M s := by
    intro l r k
    rw [w,w]
    exact prefixUnion_chain G k
  have u : Unites M s (RosterUnion M G) := by
    intro z
    simp only [rosterUnion_spec,w,prefixUnion_spec]
    exact ⟨fun ⟨b,j,h⟩ => ⟨S j,b,j,ltS.mpr (.inl rfl),h⟩,fun ⟨_,b,j,_,h⟩ => ⟨b,j,h⟩⟩
  exact ((original_regular p).cont _ _ a i u x).trans (exists_congr fun j => by rw [w])

theorem positive_probability {f : M.obj} (p : ProviderProb M f) :
    BorelProbability M (positiveLaw M f) := by
  have m := original_regular p
  refine ⟨positive_maps p,?_,?_,?_⟩
  · rw [positive_read _ ((actual_borel _).mpr (borel_empty M)),m.bot]
    exact positive_zero (empty_cut M) M.empty_spec
  · change read M (positiveLaw M f) (C M) = _
    rw [positive_read _ ((actual_borel _).mpr (borel_space M)),m.top]
    apply liftCut_inj (positive_mem (full_good M)) (cutOne_mem M)
    rw [portion_restore (full_good M),lifted_top]
  intro G g d
  rw [positive_read f ((actualBorel_sigma M).2.2.2 G g)]
  apply M.ext
  intro x
  simp only [countableCutSum_has,←positive_prefix p g d,positivePart_spec,Sets.atPair,
    positive_cont p g,exists_and_left]

theorem pair_restore {f : M.obj} (p : ProviderProb M f) :
    withPairs M (positiveLaw M f) = f := by
  apply M.ext
  intro t
  rw [withPairs_table,original_table p]
  apply exists_congr
  intro A
  apply and_congr_right
  intro a
  dsimp only
  rw [positive_read f ((actual_borel _).mpr a),portion_restore ((original_regular p).good A a)]

theorem pair_ext {f g : M.obj} (p : ProviderProb M f) (q : ProviderProb M g)
    (eq : ∀ n : N M, ∀ x : Real M,
      read M f (TapeCylinder M n x) = read M g (TapeCylinder M n x)) : f = g := by
  have r : positiveLaw M f = positiveLaw M g := by
    apply probability_eq_of_cylinders (positive_probability p) (positive_probability q)
    intro n x
    rw [positive_read f (native_borel_cylinder _ _),positive_read g (native_borel_cylinder _ _),eq]
  exact (pair_restore p).symm.trans ((congrArg (withPairs M) r).trans (pair_restore q))

end IU851.Join
