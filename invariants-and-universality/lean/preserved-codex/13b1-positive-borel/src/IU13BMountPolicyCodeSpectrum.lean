import IU13BMountPatternEntire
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

def Spectrum (a₀ : Materials M δ W θ Tower νL Pool Par) (Window : M.obj) :=
  ∀ U S, M.atPair Window U S ↔
    ∃ β, M.mem β (M.succ θ) ∧ M.mem δ β ∧ M.atPair a₀.sats β S ∧ U = M.app Tower β

theorem Materials.spectrum (a₀ : Materials M δ W θ Tower νL Pool Par) :
    ∃ Window, Spectrum a₀ Window ∧
      Parser M δ W a₀.PP a₀.rawStock a₀.F a₀.enc Pool a₀.names a₀.var a₀.main a₀.glob
        Par a₀.codes a₀.free a₀.el a₀.er a₀.ml a₀.mr a₀.mkTag a₀.fl a₀.fr a₀.bd Window := by
  obtain ⟨space,m⟩ := a₀.lev.1
  obtain ⟨X,r⟩ := M.relate space a₀.bound
    (push (M.succ θ) (push δ (push a₀.sats (M.env Tower))))
    (fun s => ∃ β, M.mem β (s 2) ∧ M.mem (s 3) β ∧
      M.atPair (s 4) β (s 1) ∧ M.atPair (s 5) β (s 0)) (by sets16410)
  change M.Rel _ _ X (fun U S => ∃ β, M.mem β (M.succ θ) ∧ M.mem δ β ∧
    M.atPair a₀.sats β S ∧ M.atPair Tower β U) at r
  have h : Spectrum a₀ X := by
    intro U S
    constructor
    · intro g
      obtain ⟨_,_,u,s,e⟩ := r.1 _ g
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) e
      obtain ⟨β,bt,db,sat,y⟩ := (r.2 _ _ u s).mp g
      exact ⟨β,bt,db,sat,(map_at m y).symm⟩
    rintro ⟨β,bt,db,sat,rfl⟩
    exact (r.2 _ _ (m.2 _ bt).1 (pair_domain a₀.satMap sat).2).mpr ⟨β,bt,db,sat,(m.2 _ bt).2⟩
  refine ⟨X,h,a₀.inc,a₀.stages,a₀.sy,a₀.rawFree,a₀.finite,a₀.pool,a₀.addr,a₀.gl,a₀.prod,a₀.lift,
    a₀.dec,⟨_,_,(h _ _).mpr ⟨_,a₀.anchor,below_top a₀.high,(a₀.satMap.2 _ a₀.anchor).2,rfl⟩⟩,?_⟩
  intro U Sat us
  obtain ⟨β,b,d,e,rfl⟩ := (h _ _).mp us
  refine ⟨a₀.lev.trans a₀.ord b,a₀.lev.ordinals a₀.ord b _ d,?_,a₀.ev _ _ b e⟩
  rw [←a₀.lev.agree a₀.stages a₀.ord (below_top (below_le a₀.ord b d)) (at_top _ _)]
  exact a₀.lev.mono a₀.ord b d

end NodeCode
end Policies
end Arena
end IU13B1.Neeman
