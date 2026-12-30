import IU13BMountPolicyCodeRegionTables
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

def Entered (e₁ : Equipped a₁ Tree Subtype High Cap) (f τ q w : M.obj) :=
  M.mem w (M.app f e₁.atoms.types) ∧ M.atPair (M.app f e₁.atoms.domain) w τ ∧
  M.atPair (M.app f e₁.atoms.arity) w (M.succ q) ∧ M.atPair (M.app f e₁.payload) w (M.app e₁.payload w)

include reg in
theorem Regional.enter (cf : M.Cofinality θ θ) (tr : M.mem τ ρ)
    (qw : M.mem q M.omega) (wt : M.mem w e₁.atoms.types)
    (wr : M.mem w (M.app W ρ)) (eq : w = Rule5.token M τ q (M.app e₁.payload w)) :
    Entered e₁ f τ q w := by
  obtain ⟨dx,cx,tx,dom,ar,pm,_⟩ := reg.tables e₁ cf
  have z := reg.src.trans
  have nw := M.laws.infinity.1.2 _ qw
  have nx := z _ reg.src.nat _ nw
  have gt := register_tokens (e₁ := e₁) z dom ar pm qw nx
  have pushed := enters_up reg.arrow nx tx dom ar pm reg.rank cx dx gt
  have dd := reg.inc.1.1.1 _ reg.small _ reg.past
  have vd : M.mem (M.app W d) (M.app W δ) :=
    (reg.lev.2 _ (at_top _ _) _).mpr ⟨d,dd,fun _ a => a⟩
  have nd := reg.lev.ordinals reg.inc.1.1 (below_top dd) _ (reg.strong.1.1.1 _ reg.strong.2.1 _ nw)
  have ne := reg.fixed _ nd
  rw [ne] at pushed
  have upper := (reg.arrow.sub_iff z reg.trans (z _ reg.rank _ vd) reg.rank).mpr
    (reg.lev.mono reg.inc.1.1 (at_top _ _) dd)
  have tp := reg.trans
  have tx' := reg.covered _ (reg.lev.ordinals reg.inc.1.1 (below_top reg.small) _ tr)
  have ts := reg.arrow.ordinal_sub_image z tp dx reg.inc.1.1 _ (reg.inc.1.1.1 _ reg.small _ tr)
  have wp := reg.covered _ wr
  have cut := reg.lev.trans reg.inc.1.1 (below_top reg.small)
  have token : M.mem (M.ordered τ (M.ordered (M.succ q) (M.app e₁.payload w))) (M.app W ρ) :=
    (congrArg (fun x => M.mem x (M.app W ρ)) eq).mp wr
  have ir := (ordered_parts cut token).2
  have ip := reg.covered _ ir
  obtain ⟨nr,br⟩ := ordered_parts cut ir
  have bp := reg.covered _ br
  have low := (M.laws.power_spec _ _).mp (e₁.pm.2 _ wt).1
  obtain ⟨m,h,k,l⟩ := pushed _ tx' _ bp _ wp _ ip ts
    (fun _ _ b => reg.codes (a₁ := a₁) (low _ b) (cut _ br _ b)) (upper _ (reg.large _ wr))
    ((ordered_in_iff tp ip (reg.covered _ nr) bp).mpr rfl)
    ((ordered_in_iff tp wp tx' ip).mpr eq)
  exact ⟨m,(graphIn_iff tp (reg.arrow.1.2 _ dom).1 wp tx').mp h,
    (graphIn_iff tp (reg.arrow.1.2 _ ar).1 wp (reg.covered _ nr)).mp k,
    (graphIn_iff tp (reg.arrow.1.2 _ pm).1 wp bp).mp l⟩

end NodeCode
end Policies
end Arena
end IU13B1.Neeman
