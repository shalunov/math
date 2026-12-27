import IU851PairIdentity
open IU823FO IU16410 Classical
noncomputable section
namespace IU851.Join
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000


open IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw
open IU862.Native.Bridge

theorem fair_tape_mass {f : M.obj} (p : ProviderCoin M f) (n : N M) (r : Real M) :
    IU845.FractionValue M.omega (1 : N M).v (width n).v (read M f (TapeCylinder M n r)) := by
  have uniform (k : N M) (s A : M.obj) (hs : M.mem s (C M)) (a : Cylinder M k s A) :
      read M f A = read M f (dark k) := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,u⟩ := p.2 _ k.ok
    have dc : M.mem M.empty (C M) := (M.power_spec _ _).mpr (empty_sub _)
    exact (typed p.1.1.1 (u s A hs ((cylinder _ _ _).mpr a))).2.2.trans
      (typed p.1.1.1 (u _ _ dc ((cylinder _ _ _).mpr (dark_cyl k)))).2.2.symm
  rw [uniform n _ _ ((IU882.C_spec _).mpr ⟨r,rfl⟩) (tape_cyl n r)]
  exact dark_fraction p.1 (fun k s A hs => uniform k s A
    ((M.power_spec _ _).mpr (fun i h => subomega k _ (hs i h)))) n

theorem provider_unique {f g : M.obj} (p : ProviderCoin M f) (q : ProviderCoin M g) :
    f = g := by
  apply pair_ext p.1 q.1
  intro n x
  exact M.ext _ _ fun t => (fair_tape_mass p n x t).trans (fair_tape_mass q n x t).symm

theorem fair_unique {f g : M.obj} (p : Fair M f) (q : Fair M g) : f = g := by
  have e := provider_unique (coin_encode p) (coin_encode q)
  exact (prob_roundtrip p.1).symm.trans ((congrArg (recode M) e).trans (prob_roundtrip q.1))

theorem fair_identity {μ f : M.obj} (p : NativeFair M μ) :
    Fair M f ↔ f = recode M (withPairs M μ) := by
  have h := coin_decode (withPairs_coin p)
  exact ⟨fun b => fair_unique b h,fun e => e.symm ▸ h⟩

theorem fair_existsUnique (ad : AD M) : ∃! f, Fair M f := by
  obtain ⟨μ,⟨h,_,f⟩,_⟩ := lifted_fair_existsUnique ad
  exact ⟨_,f,fun _ p => (fair_identity h).mp p⟩

theorem prob_exact (M : Model.{u}) (μ : M.obj) :
    BorelProb M μ ↔ ProviderProb M (recode M μ) ∧ recode M (recode M μ) = μ :=
  ⟨fun p => ⟨prob_encode p,prob_roundtrip p⟩,fun ⟨q,e⟩ => e ▸ prob_decode q⟩

theorem provider_exact (M : Model.{u}) (μ : M.obj) :
    ProviderProb M μ ↔ BorelProb M (recode M μ) ∧ recode M (recode M μ) = μ :=
  ⟨fun p => ⟨prob_decode p,roundtrip p.1.1⟩,fun ⟨q,e⟩ => e ▸ prob_encode q⟩

theorem fair_exact (M : Model.{u}) (f : M.obj) :
    Fair M f ↔ ProviderCoin M (recode M f) ∧ recode M (recode M f) = f :=
  ⟨fun p => ⟨coin_encode p,prob_roundtrip p.1⟩,fun ⟨q,e⟩ => e ▸ coin_decode q⟩

end IU851.Join
