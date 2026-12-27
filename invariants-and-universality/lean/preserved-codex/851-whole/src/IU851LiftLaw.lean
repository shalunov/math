import IU851LiftAdd
open IU823FO IU16410 Classical
noncomputable section
namespace IU851.Join
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000


open IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw
open IU862.Native.Bridge

def withPairs (M : Model.{u}) (μ : M.obj) :=
  InternalGraph M (ActualBorel M) (fun A => liftCut M (read M μ A))

theorem withPairs_table (μ : M.obj) :
    Table M (withPairs M μ) (fun A => liftCut M (read M μ A)) := by
  intro t
  exact (internal_graph_spec (I:=ActualBorel M) (vLiftCut ((V.const μ).rd (V.root M))) t).trans
    (exists_congr fun A => and_congr_left' (actual_borel A))

theorem withPairs_regular {μ : M.obj} (m : BorelProbability M μ) :
    Regular M (fun A => liftCut M (read M μ A)) := by
  refine ⟨?_,?_,?_,?_,fun _ _ => lifted_continuity m⟩
  · intro A a
    have h := (actual_borel _).mpr a
    exact lifted_good (m.1.2 _ h) (probability_cut_bounded m h)
  · rw [m.2.1,liftCut_empty]
  · change liftCut M (read M μ (IU882.C M)) = full M
    rw [m.2.2.1,lifted_top]
  intro A B a b d
  have u := (actual_borel _).mpr a
  have v := (actual_borel _).mpr b
  have r := probability_add_two m u v (fun x e => d x e.1 e.2)
  have w := probability_cut_bounded m ((actual_borel _).mpr (borel_union a b))
  change read M μ (cup M A B) = _ at r
  rw [r] at w ⊢
  exact lifted_add (m.1.2 _ u) (m.1.2 _ v) (probability_cut_bounded m u)
    (probability_cut_bounded m v) w

theorem withPairs_probability {μ : M.obj} (m : BorelProbability M μ) :
    ProviderProb M (withPairs M μ) := (withPairs_table μ).law (withPairs_regular m)

theorem withPairs_null {μ A : M.obj} (m : BorelProbability M μ) (a : Borel M A) :
    read M (withPairs M μ) A = M.empty ↔ read M μ A = M.empty := by
  rw [(withPairs_table μ).readout a]
  exact liftCut_zero_iff (m.1.2 _ ((actual_borel _).mpr a))

theorem withPairs_coin {μ : M.obj} (p : NativeFair M μ) : ProviderCoin M (withPairs M μ) := by
  apply fair_of_symmetric (withPairs_probability p.1)
  intro n s A hs a
  rw [(withPairs_table μ).readout (cyl_event hs a),(withPairs_table μ).readout (dark_event n)]
  obtain ⟨x,rfl⟩ := concrete_cyl hs a
  obtain ⟨y,hy⟩ := concrete_cyl (empty_sub _) (dark_cyl n)
  rw [hy]
  obtain ⟨i,h,u⟩ := native_fair_cylinder p n x
  obtain ⟨j,k,v⟩ := native_fair_cylinder p n y
  obtain rfl := twoPower_unique_native h k
  exact IU822Internal.Budget.rational_unique (native_zf M) u v

theorem lifted_fair_existsUnique (ad : AD M) :
    ∃! μ, NativeFair M μ ∧ ProviderCoin M (withPairs M μ) ∧ Fair M (recode M (withPairs M μ)) := by
  obtain ⟨μ,p⟩ := native_fair_exists ad
  have c := withPairs_coin p
  exact ⟨μ,⟨p,c,coin_decode c⟩,fun _ h => (native_fair_existsUnique ad).unique h.1 p⟩

end IU851.Join
