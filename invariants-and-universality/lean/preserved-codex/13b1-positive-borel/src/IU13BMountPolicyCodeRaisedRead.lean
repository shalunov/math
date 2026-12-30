import IU13BMountPolicyCodeRaisedTest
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

def ReadsUntil (a₀ : Materials M δ W θ Tower νL Pool Par)
    (β q ρ a C₀ x y J f : M.obj) :=
  Rule5.MinusCut M (M.app f C₀) (M.app f J) (M.app f y) (M.app f x) ∧
  ∀ t, M.mem t ρ → ∀ L, LanguageRow a₀ q t L → ∀ p, M.mem p L →
    ((M.atPair (M.app a₀.sats β) p a ↔ M.mem p (M.app f x)) ∧
     (M.atPair (M.app a₀.sats β) p a ↔ M.mem p (M.app f C₀) ∧
      ∃ v, M.atPair (M.app f J) p v ∧ M.mem v (M.app f y)))

theorem Raised.read (raised : Raised a₀ α ρ d T j f)
    (h : Transport a₀ β g q d i α E P T c j a C₀ x C B y J)
    (bt : M.mem (M.succ β) (M.succ θ)) (db : M.mem δ β) (qw : M.mem q M.omega)
    (dr : M.mem d ρ) (ri : M.mem ρ i) (ia : M.mem i α) (ad : M.mem α δ)
    (reg : Inaccessible M ρ) :
    ReadsUntil a₀ β q ρ a C₀ x y J f := by
  have id := a₀.inc.1.1.1 _ ad _ ia
  have rd := a₀.inc.1.1.1 _ id _ ri
  have ra := (ord_mem a₀.inc.1.1 ad).1 _ ia _ ri
  have sub := h.lower.oldLanguage.smaller bt db rd reg dr qw h.lower.padded
  have cut := raised.image_cut h ra reg rd sub
  have xa : M.mem x (M.app W α) := (a₀.stages.2 _ (below_top ad) _).mpr
    ⟨ρ,ra,fun _ m => sub _ ((h.lower.oldTruth _).mp m).1⟩
  refine ⟨cut,?_⟩
  intro t tr L lang p pl
  have pc := lang.widen h.lower.newLanguage ((ord_mem a₀.inc.1.1 id).1 _ ri _ tr) id _ pl
  have low := lang.smaller bt db rd reg tr qw h.lower.padded _ pl
  have eq : M.atPair (M.app a₀.sats β) p a ↔ M.mem p (M.app f x) :=
    ((h.lower.newTruth _).trans (and_iff_right pc)).symm.trans
      ((h.lower.projected _ pc).trans (raised.test xa low).symm)
  exact ⟨eq,eq.trans (cut p)⟩

end NodeCode
end Policies
end Arena
end IU13B1.Neeman
