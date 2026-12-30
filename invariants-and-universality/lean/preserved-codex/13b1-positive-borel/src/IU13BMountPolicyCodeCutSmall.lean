import IU13BMountPolicyCodeCutSubsets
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

namespace Cut
open Rule5 Rule5.Scope

structure LocalStock (M : ZFCModel.{0}) (U : M.obj) : Prop where
  stock : IU13B1.Neeman.Fragment M U
  lists : HasLists M U U
  cut : FiniteCuts M U

theorem LocalStock.assignment (h : LocalStock M U) (xu : M.mem X U) (nw : M.mem n M.omega)
    (m : M.Map f n X) : M.mem f U := by
  have p := h.stock
  have lift : M.Map f n U := ⟨m.1,fun _ a => ⟨p.trans _ xu _ (m.2 _ a).1,(m.2 _ a).2⟩⟩
  have sub := M.omega_ord.1 _ nw
  obtain ⟨q,mq,s,_⟩ := levy_extend_domain lift sub p.nat
  have eq i (hi : M.mem i n) := map_at mq (show M.atPair q i (M.app f i) from s _ (m.2 _ hi).2)
  obtain ⟨g,gu,mg,_,same⟩ := p.restrict (p.trans _ p.nat _ nw) xu (h.lists _ mq) mq sub
    (fun i hi => by rw [eq i hi]; exact (m.2 _ hi).1)
  exact (M.map_ext mg m fun i hi => (same i hi).trans (eq i hi)) ▸ gu

theorem LocalStock.support (h : LocalStock M U) (xu : M.mem X U) (nw : M.mem n M.omega)
    (su : M.mem S U) (sc : Rule5.Scope.Support M U n X S) (c : codes M n X R) :
    S = R :=
  M.laws.ext _ _ fun z => ⟨fun zs => (c z).mpr ((sc _ (h.stock.trans _ su _ zs)).mp zs),
    fun zr => (sc _ (h.assignment xu nw ((c _).mp zr))).mpr ((c _).mp zr)⟩

end Cut
end NodeCode
end Policies
end Arena
end IU13B1.Neeman
