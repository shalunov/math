import IU13BMountPolicyCodeEnter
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

def PayloadRule (M : ZFCModel.{0}) (X T B R q p : M.obj) :=
  ∀ w, M.mem w X → ∀ b, M.mem b X →
    M.mem w T → graphIn M X B w b → M.mem p b → graphIn M X R w q

theorem payload_up (el : Elementary M X P f) (tx : M.isTrans X) (tp : M.isTrans P)
    (tm : M.mem T X) (bm : M.mem B X) (rm : M.mem R X) (qm : M.mem q X)
    (pm : M.mem p X) (law : ∀ w, M.mem w T → M.mem p (M.app B w) → M.atPair R w q)
    (map : M.Map B T C) (wt : M.mem w (M.app f T)) (xb : M.mem x P)
    (wb : M.atPair (M.app f B) w x) (px : M.mem (M.app f p) x) :
    M.atPair (M.app f R) w (M.app f q) := by
  have test : Adm M (fun Z v => PayloadRule M Z (v 2) (v 3) (v 4) (v 5) (v 6)) :=
    ((Emb.member M 0 2).imp ((graphIn_adm_wide M 7 3 0 1 (by decide) (by decide) (by decide)).imp
      ((Emb.member M 6 1).imp (graphIn_adm_wide M 7 4 0 5 (by decide) (by decide) (by decide))))
      |>.all 1 |>.all 0)
  have ground : PayloadRule M X T B R q p := by
    intro v vx y yx vt vy py
    apply (graphIn_iff tx rm vx qm).mpr
    apply law _ vt
    rwa [map_at map ((graphIn_iff tx bm vx yx).mp vy)]
  let row := fun i : Nat => if i = 2 then T else if i = 3 then B else if i = 4 then R else q
  have h i (_ : i < 6) : M.mem (row i) X := by
    unfold row
    split
    · exact tm
    split
    · exact bm
    split <;> assumption
  have u : PayloadRule M P (M.app f T) (M.app f B) (M.app f R) (M.app f q) (M.app f p) :=
    (elementary_transfer_parameters el test 6 row pm h).mp ground
  have wp := tp _ (el.1.2 _ tm).1 _ wt
  exact (graphIn_iff tp (el.1.2 _ rm).1 wp (el.1.2 _ qm).1).mp
    (u _ wp _ xb wt ((graphIn_iff tp (el.1.2 _ bm).1 wp xb).mpr wb) px)

end NodeCode
end Policies
end Arena
end IU13B1.Neeman
