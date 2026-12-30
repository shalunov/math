import IU13BMountPolicyCodeTwinKey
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
def dict (M : ZFCModel.{0}) (EncName K t : M.obj) :=
  pair M (M.app EncName M.empty) (M.app EncName M.one) K t

theorem separate (book : AddressBook M EncName Var namedδ) :
    M.app EncName M.empty ≠ M.app EncName M.one := by
  intro eq
  have z := M.laws.infinity.1.1
  have a := book.inj M.empty M.one z (M.laws.infinity.1.2 _ z) eq
  have h : M.mem M.empty M.one := at_top _ _
  rw [←a] at h
  exact M.laws.empty_spec _ h

theorem typed (book : AddressBook M EncName Var namedδ) (fn : FiniteNames M EncName Pool Names)
    (kp : M.mem K Pool) (tp : M.mem t Pool) : M.mem (dict M EncName K t) Names := by
  have z := M.laws.infinity.1.1
  have o := M.laws.infinity.1.2 _ z
  refine (fn _).mpr ⟨M.two,_,M.laws.infinity.1.2 _ o,graph (separate book) kp tp,?_⟩
  intro i hi
  rcases (M.laws.pair_spec _ _ _).mp hi with rfl|rfl
  · exact ⟨_,below_top (at_top _ _),(book.enc.2 _ z).2⟩
  exact ⟨_,at_top _ _,(book.enc.2 _ o).2⟩
end TwinKey
end NodeCode
end Policies
end Arena
end IU13B1.Neeman
