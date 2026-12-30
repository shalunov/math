import IU13BMountPolicyCodeDescriptions
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU16410.ZFCModel.Bank13B2
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.StemCode IU13B1.NativeProjection
open IU11121.Forcing IU11121.Extension
namespace Arena
variable {M : ZFCModel.{0}} {δ κ F d T U W P Q A B D R S π x y l r a z f g h n p w t C H : M.obj}
open IU13B1.NativeGstar IU13B1.NativeGstar.Rule5Mount
namespace Policies
variable {b : GStarAtoms M} {d₀ : Book M}
variable {J K O V I E G L N Y Z X R₀ χ Γ W₀ P₀ X₀ B₀ U₀ V₀ A₀ : M.obj}
variable {Payload Marks rankX Clock append raw ii typ start act pos after pre : M.obj}
variable {k i j u s m a' c h' p' z' x' t' : M.obj}
set_option maxRecDepth 18000
set_option maxHeartbeats 30000000

open IU13B1.RankClock IU13B1.RankClock.Rule5.Frame IU13B1.RankClock.Rule5.Frame.Uniform
namespace NodeCode
variable {Prod Raw Idx Window Free Nm Var Global q α β key : M.obj}

open Rule5.HistoryMark Rule5.Scope
variable {EncName Pool Names namedδ Par Codes FF EL ER ML MR Mk Fl Fr Bdy Sats Tower θ Sat mark : M.obj}

variable {μ ν D₀ D₁ νL νH Worlds Lang Payload : M.obj}

theorem profiles (M : ZFCModel.{0}) (θ Tower Sats D : M.obj) :
    ∃ f, M.Map f θ (M.power D) ∧ ∀ α z, M.mem α θ →
      (M.mem z (M.app f α) ↔ M.mem z D ∧ Profile M M.empty M.omega Tower Sats α z) := by
  obtain ⟨R,r⟩ := M.relate θ (M.power D)
    (push M.empty (push M.omega (push Tower (push Sats (M.env D)))))
    (fun s => ∀ z, M.mem z (s 1) ↔ M.mem z (s 6) ∧
      Profile M (s 2) (s 3) (s 4) (s 5) (s 0) z) (by unfold Profile AtHeight Slots; sets16410)
  change M.Rel θ (M.power D) R (fun α X => ∀ z,
    M.mem z X ↔ M.mem z D ∧ Profile M M.empty M.omega Tower Sats α z) at r
  obtain ⟨f,fm,read⟩ := select r (by
    intro α _
    obtain ⟨X,h⟩ := M.cut D (push M.empty (push M.omega (push Tower (push Sats (M.env α)))))
      (fun s => Profile M (s 1) (s 2) (s 3) (s 4) (s 5) (s 0))
      (by unfold Profile AtHeight Slots; sets16410)
    exact ⟨_,(M.laws.power_spec _ _).mpr (fun _ m => ((h _).mp m).1),h⟩)
  exact ⟨f,fm,fun _ _ h => read _ h _⟩

def AgreesAt (M : ZFCModel.{0}) (Trees Γ Codes Tower Sats l r : M.obj) :=
  ∀ S k v C B, M.mem S Trees → M.mem k M.omega → M.Map v k Γ → M.sub C Codes → M.sub B Codes →
    (AtHeight M M.empty M.omega Tower Sats l S k v C B ↔
      AtHeight M M.empty M.omega Tower Sats r S k v C B)

theorem matched (reg : M.Cofinality θ θ) (wt : M.mem M.omega θ)
    (small : M.mem μ θ) (number : M.Map d (M.power D) μ) (inj : M.InjOn d (M.power D))
    (desc : Descriptions M Worlds Γ Codes D) (start : M.mem ν θ) (Tower Sats : M.obj) :
    ∃ l r, M.mem ν l ∧ M.mem l θ ∧ M.mem (M.succ (triple M l)) r ∧ M.mem r θ ∧
      AgreesAt M Worlds Γ Codes Tower Sats l r := by
  obtain ⟨f,m,c⟩ := profiles M θ Tower Sats D
  obtain ⟨l,r,vl,lt,lr,rt,eq⟩ := spaced_collision reg wt small number inj m start
  refine ⟨l,r,vl,lt,lr,rt,?_⟩
  intro S k v C B tree kw vm ca ba
  have z := desc _ _ _ _ _ tree kw vm ca ba
  have a := c l (description M S k v C B) lt
  have b := c r (description M S k v C B) rt
  rw [eq] at a
  exact profile_iff.symm.trans ((and_iff_right z).symm.trans
    (a.symm.trans (b.trans ((and_iff_right z).trans profile_iff))))

end NodeCode
end Policies
end Arena
end IU13B1.Neeman
