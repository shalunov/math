import IU13BMountPolicyCodeWiderLanguage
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

def Raised (_a₀ : Materials M δ W θ Tower νL Pool Par) (α ρ d T j f : M.obj) :=
  ∃ V j₀ E' F' H' K l r T' U' P' G,
    levels M α V ∧ M.app V α = M.app W α ∧ M.app V ρ = M.app W ρ ∧
    M.mem (M.app j (M.app W α)) T ∧
    (∀ z, M.mem z (M.app W α) → M.app j₀ z = M.app j z) ∧
    Derived.Extended M (M.app Tower θ) α V (M.app j (M.app W α)) j₀ d ρ E' F' H' K l r T' U' P' G f

theorem Transport.raise (h : Transport a₀ β g q d i α E P T c j a C₀ x C B y J)
    (cf : M.Cofinality θ θ) (dt : M.mem δ θ)
    (dr : M.mem d ρ) (ri : M.mem ρ i) (ia : M.mem i α) (ad : M.mem α δ)
    (reg : Inaccessible M ρ) (ina : Inaccessible M α) : ∃ f, Raised a₀ α ρ d T j f := by
  have s := h.lower.map
  have ra := ina.1.1.1 _ ia _ ri
  have da := ina.1.1.1 _ ra _ dr
  obtain ⟨V,lev⟩ := a₀.stages.restrict a₀.inc.1.1 ad
  have top := a₀.stages.agree lev a₀.inc.1.1 (below_top ad) (at_top _ _)
  have support := a₀.stages.agree lev a₀.inc.1.1 (below_top ad) (below_top ra)
  have el := s.elementary
  have strength := s.strength
  rw [top] at el strength
  obtain ⟨j₀,E',F',H',K,l,r,iss,agree⟩ := Derived.lower_issuer ina lev dr ra reg
    el s.transitive strength s.fixed (h.bound _ ri)
  have at' := a₀.ord.1 _ dt _ ad
  have inc : M.sub (M.app V α) (M.app Tower θ) := by
    rw [←a₀.lev.agree lev a₀.ord (below_top at') (at_top _ _)]
    exact a₀.lev.mono a₀.ord (at_top _ _) at'
  obtain ⟨T',U',P',G,f,large⟩ := iss.outer cf a₀.lev inc (a₀.ord.1 _ at' _ da)
  have tx := (s.elementary.1.2 _ ((M.laws.power_spec _ _).mpr (show M.sub (M.app W α) (M.app W α)
    from fun _ h' => h'))).1
  refine ⟨f,V,j₀,E',F',H',K,l,r,T',U',P',G,lev,top.symm,support.symm,tx,?_,?_⟩
  · rwa [top]
  rwa [top]

end NodeCode
end Policies
end Arena
end IU13B1.Neeman
