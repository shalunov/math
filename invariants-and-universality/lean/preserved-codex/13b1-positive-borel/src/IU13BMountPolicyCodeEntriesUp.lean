import IU13BMountPolicyCodeIssuerEntry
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

theorem enters_up (el : Elementary M X P f) (nx : M.mem n X) (ux : M.mem U X)
    (dx : M.mem D X) (ax : M.mem A X) (bx : M.mem B X) (sx : M.mem S X)
    (cx : M.mem C X) (dz : M.mem δ X) (law : Enters M X n U D A B S C δ) :
    Enters M P (M.app f n) (M.app f U) (M.app f D) (M.app f A)
      (M.app f B) (M.app f S) (M.app f C) (M.app f δ) := by
  let row := fun i : Nat => if i = 4 then n else if i = 5 then U else if i = 6 then D
    else if i = 7 then A else if i = 8 then B else if i = 9 then S else C
  have h i (_ : i < 11) : M.mem (row i) X := by
    unfold row
    split
    · exact nx
    split
    · exact ux
    split
    · exact dx
    split
    · exact ax
    split
    · exact bx
    split <;> assumption
  exact (elementary_transfer_parameters el (enters_adm M) 11 row dz h).mp law

theorem register_tokens (tx : M.isTrans X)
    (dx : M.mem e₁.atoms.domain X) (ax : M.mem e₁.atoms.arity X)
    (px : M.mem e₁.payload X) (qw : M.mem q M.omega) (nx : M.mem (M.succ q) X) :
    Enters M X (M.succ q) e₁.atoms.types e₁.atoms.domain e₁.atoms.arity
      e₁.payload (M.app W δ) a₁.codes δ := by
  intro t tm b bm w wm r rm td sub wr inner outer
  obtain rfl := (ordered_in_iff tx rm nx bm).mp inner
  obtain rfl := (ordered_in_iff tx wm tm rm).mp outer
  obtain ⟨wt,wd,wa,wb⟩ := e₁.tokens _ _ _ td qw (fun _ z => sub _ (tx _ bm _ z) z) wr
  exact ⟨wt,(graphIn_iff tx dx wm tm).mpr wd,(graphIn_iff tx ax wm nx).mpr wa,
    (graphIn_iff tx px wm bm).mpr wb⟩

end NodeCode
end Policies
end Arena
end IU13B1.Neeman
