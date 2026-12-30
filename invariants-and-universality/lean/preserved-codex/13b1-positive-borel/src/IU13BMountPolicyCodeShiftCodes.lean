import IU13BMountPolicyCodeShiftNames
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

theorem products_move (el : Elementary M X P f) (tx : M.isTrans X) (tp : M.isTrans P)
    (ax : M.mem A X) (bx : M.mem B X) (cx : M.mem C X) (prod : M.Product A B C)
    (a' : M.mem x (M.app f A)) (b' : M.mem y (M.app f B)) :
    M.mem (M.ordered x y) (M.app f C) := by
  have leg := graphIn_adm_wide M 7 2 3 4 (by decide) (by decide) (by decide)
  have law := (((Emb.member M 3 0).and (Emb.member M 4 1)).imp leg).all 4 |>.all 3
  have ground : ∀ s, M.mem s X → ∀ t, M.mem t X →
      M.mem s A ∧ M.mem t B → graphIn M X C s t := by
    intro s sx t tx' q
    exact (graphIn_iff tx cx sx tx').mpr ((prod _).mpr ⟨s,t,q.1,q.2,rfl⟩)
  have xp := tp _ (el.1.2 _ ax).1 _ a'
  have yp := tp _ (el.1.2 _ bx).1 _ b'
  exact (graphIn_iff tp (el.1.2 _ cx).1 xp yp).mp
    ((el.transfer3 law ax bx cx).mp ground x xp y yp ⟨a',b'⟩)

include reg in
theorem Regional.codes (pc : M.mem p a₁.codes) (pr : M.mem p (M.app W ρ)) :
    M.mem p (M.app f a₁.codes) := by
  obtain ⟨c,m,cr,mn,rfl⟩ := (a₁.prod _).mp pc
  have sub := reg.inc.1.1.1 _ reg.small _ reg.past
  obtain ⟨W',lev⟩ := reg.lev.restrict reg.inc.1.1 sub
  have small : M.mem a₁.rawStock (M.app W d) := by
    rw [reg.lev.agree lev reg.inc.1.1 (below_top sub) (at_top _ _)]
    exact parse_raw_rank reg.strong lev a₁.sy
  have rx := reg.src.trans _ reg.rank _
    (reg.lev.mono reg.inc.1.1 (at_top _ _) sub _ small)
  have rf : M.mem c (M.app f a₁.rawStock) := by rwa [reg.fixed _ small]
  have mr := (ordered_parts (reg.lev.trans reg.inc.1.1 (below_top reg.small)) pr).2
  exact products_move reg.arrow reg.src.trans reg.trans rx (reg.inside a₁ a₁.names_low)
    (reg.inside a₁ a₁.codes_low) a₁.prod rf (reg.names mn mr)

end NodeCode
end Policies
end Arena
end IU13B1.Neeman
