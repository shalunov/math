import IU13BMountNearDuoSheetReaderWorking
import IU13BMountNearDuoSheetReaderRootStretch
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

variable {νL : M.obj}

variable {Tree Subtype High Cap : M.obj}
variable {a₀ : Materials M δ W θ Tower νL Pool Par}

variable {e : Equipped a₀ Tree Subtype High Cap}

variable {Worlds νH τ ξ ψ : M.obj}

open Rule5.Scope
variable {PS PR B' D' : M.obj}

variable {C₀ Low Small t₃ t₄ t₅ t₆ t₇ : M.obj}

open IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.SyntaxAll

variable {Signed Lq v : M.obj}

variable {i₀ α₀ K₀ R' Y' j₀ E' F' H' l₀ r' : M.obj}

variable {ρ i' a'₀ r₀ f₀ t₀ T' G' Y₀ U' j' : M.obj}

variable {a₁ : Materials M δ W θ Tower νL (M.app W δ) Par}
variable {e₁ : Equipped a₁ Tree Subtype High Cap}
variable (reg : Regional M δ W (M.app Tower θ) P d ρ f)

variable {μ f' z₀ P' : M.obj}

variable {r₁ : GStarRound M}
namespace TwinKey
def pair (M : ZFCModel.{0}) (z o K t : M.obj) :=
  M.pair (M.ordered z t) (M.ordered o K)

theorem read {o : M.obj} :
    M.atPair (pair M z o K t) i x ↔ (i = z ∧ x = t) ∨ (i = o ∧ x = K) := by
  constructor
  · intro h
    exact ((M.laws.pair_spec _ _ _).mp h).imp (ordered_inj (M := M)) (ordered_inj (M := M))
  rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
  · exact (M.laws.pair_spec _ _ _).mpr (.inl rfl)
  exact (M.laws.pair_spec _ _ _).mpr (.inr rfl)

theorem graph {o : M.obj} (diff : z ≠ o) (kp : M.mem K Pool) (tp : M.mem t Pool) :
    M.Map (pair M z o K t) (M.pair z o) Pool := by
  have zz : M.mem z (M.pair z o) := (M.laws.pair_spec _ _ _).mpr (.inl rfl)
  have oo : M.mem o (M.pair z o) := (M.laws.pair_spec _ _ _).mpr (.inr rfl)
  have rel : M.Rel (M.pair z o) Pool (pair M z o K t) (M.atPair (pair M z o K t)) := by
    refine ⟨?_,fun _ _ _ _ => Iff.rfl⟩
    intro x h
    rcases (M.laws.pair_spec _ _ _).mp h with h|h
    · exact ⟨z,t,zz,tp,h⟩
    exact ⟨o,K,oo,kp,h⟩
  apply (rel.map ?_).1
  intro i hi
  rcases (M.laws.pair_spec _ _ _).mp hi with rfl|rfl
  · refine ⟨t,tp,read.mpr (.inl ⟨rfl,rfl⟩),?_⟩
    exact fun _ _ h => (read.mp h).elim And.right (fun e => (diff e.1).elim)
  refine ⟨K,kp,read.mpr (.inr ⟨rfl,rfl⟩),?_⟩
  exact fun _ _ h => (read.mp h).elim (fun e => (diff e.1.symm).elim) And.right
end TwinKey
end NodeCode
end Policies
end Arena
end IU13B1.Neeman
