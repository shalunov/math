import IU13BMountPolicyCodeEntriesUp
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

include reg in
theorem Regional.tables (e₁ : Equipped a₁ Tree Subtype High Cap) (cf : M.Cofinality θ θ) :
    M.mem δ (M.app Tower θ) ∧ M.mem a₁.codes (M.app Tower θ) ∧
    M.mem e₁.atoms.types (M.app Tower θ) ∧ M.mem e₁.atoms.domain (M.app Tower θ) ∧
    M.mem e₁.atoms.arity (M.app Tower θ) ∧ M.mem e₁.payload (M.app Tower θ) ∧
    M.mem e₁.lang (M.app Tower θ) := by
  have dx := reg.inside a₁ (reg.lev.ordinals reg.inc.1.1 (at_top _ _))
  have cx := reg.inside a₁ a₁.codes_low
  have sx := reg.inside a₁ e₁.sub
  have wt := reg.src.nat
  have lim := regular_limit cf (show M.mem M.omega θ from
    a₁.ord.1 _ (below_le a₁.ord a₁.anchor (at_top _ _)) _
      ((ord_mem a₁.ord (below_le a₁.ord a₁.anchor (at_top _ _))).1 _ a₁.high _ reg.inc.2.1))
  have px : M.mem (M.power a₁.codes) (M.app Tower θ) := by
    obtain ⟨i,it,s⟩ := (a₁.lev.2 _ (at_top _ _) _).mp cx
    have u := lim _ it
    refine (a₁.lev.2 _ (at_top _ _) _).mpr ⟨_,u,?_⟩
    intro x h
    exact (a₁.lev.2 _ (below_top u) _).mpr ⟨i,at_top _ _,fun _ y =>
      s _ ((M.laws.power_spec _ _).mp h _ y)⟩
  have mp {A F : M.obj} (ax : M.mem A (M.app Tower θ))
      (m : M.Map F e₁.atoms.types A) : M.mem F (M.app Tower θ) := by
    apply Large.Lift.has_tables a₁.ord lim a₁.lev sx ax
    intro x h
    obtain ⟨i,im,rfl⟩ := m.1 _ h
    exact ⟨_,_,im,(m.2 _ im).1,rfl⟩
  exact ⟨dx,cx,sx,mp dx e₁.dm,mp wt e₁.ar,mp px e₁.pm,mp px e₁.lm⟩

end NodeCode
end Policies
end Arena
end IU13B1.Neeman
