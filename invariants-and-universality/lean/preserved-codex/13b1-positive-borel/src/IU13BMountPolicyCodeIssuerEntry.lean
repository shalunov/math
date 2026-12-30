import IU13BMountPolicyCodeShiftCodes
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

def Enters (M : ZFCModel.{0}) (X n Types Dom Ar Pay Stock Codes δ : M.obj) :=
  ∀ t, M.mem t X → ∀ b, M.mem b X → ∀ w, M.mem w X → ∀ r, M.mem r X →
    M.mem t δ → (∀ z, M.mem z X → M.mem z b → M.mem z Codes) → M.mem w Stock →
    OrderedIn M X r n b → OrderedIn M X w t r →
    M.mem w Types ∧ graphIn M X Dom w t ∧ graphIn M X Ar w n ∧ graphIn M X Pay w b

theorem enters_adm (M : ZFCModel.{0}) : Adm M (fun X v =>
    Enters M X (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) (v 10) (v 11)) := by
  have dom := graphIn_adm_wide M 13 6 2 0 (by decide) (by decide) (by decide)
  have ar := graphIn_adm_wide M 13 7 2 4 (by decide) (by decide) (by decide)
  have pay := graphIn_adm_wide M 13 8 2 1 (by decide) (by decide) (by decide)
  have inn := ordered_test M 3 4 1 (by decide) (by decide) (by decide)
  have out := ordered_test M 2 0 3 (by decide) (by decide) (by decide)
  have sz := ((Emb.member M 12 1).imp (Emb.member M 12 10)).all 12
  have res := (Emb.member M 2 5).and (dom.and (ar.and pay))
  have q := (Emb.member M 0 11).imp (sz.imp ((Emb.member M 2 9).imp (inn.imp (out.imp res))))
  refine (q.all 3 |>.all 2 |>.all 1 |>.all 0).congr ?_
  intro Z v
  simp (disch := decide) only [Enters,Function.update_self,Function.update_of_ne]

end NodeCode
end Policies
end Arena
end IU13B1.Neeman
