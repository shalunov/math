import IU13BMountPolicyCodeRaise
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

theorem Raised.test (raised : Raised a₀ α ρ d T j f) (xa : M.mem x (M.app W α))
    (yr : M.mem y (M.app W ρ)) : M.mem y (M.app f x) ↔ M.mem y (M.app j x) := by
  obtain ⟨V,j₀,_,_,_,_,_,_,_,_,_,_,_,top,sup,_,eq,s⟩ := raised
  rw [←top] at xa
  rw [←sup] at yr
  rw [←top] at eq
  rw [←eq _ xa]
  exact s.test _ xa _ yr

theorem Raised.image_cut (raised : Raised a₀ α ρ d T j f)
    (h : Transport a₀ β g q d i α E P T c j a C₀ x C B y J) (ra : M.mem ρ α) (reg : Inaccessible M ρ)
    (rd : M.mem ρ δ) (sub : M.sub C₀ (M.app W ρ)) :
    Rule5.MinusCut M (M.app f C₀) (M.app f J) (M.app f y) (M.app f x) := by
  have sm := small_endomorphism a₀.inc a₀.stages rd reg sub h.map
  obtain ⟨V,j₀,_,_,_,_,_,_,_,_,_,_,lev,top,sup,_,_,s⟩ := raised
  have into z (hz : M.sub z (M.app W ρ)) : M.mem z (M.app Tower θ) :=
    s.inside _ ((lev.2 _ (at_top _ _) _).mpr ⟨ρ,ra,by rwa [sup]⟩)
  exact cut_image s.arrow s.plane.loc.trans s.plane.trans (into _ sub)
    (into _ ((M.laws.power_spec _ _).mp sm))
    (into _ fun _ m => sub _ ((h.top _).mp m).1)
    (into _ fun _ m => sub _ ((h.lower.oldTruth _).mp m).1) h.localCut

end NodeCode
end Policies
end Arena
end IU13B1.Neeman
