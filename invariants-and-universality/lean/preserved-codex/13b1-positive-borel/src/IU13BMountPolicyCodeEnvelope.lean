import IU13BMountDeriveTowerStability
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

structure Envelope (a₀ : Materials M δ W θ Tower νL Pool Par)
    (α ρ d T j f U μ V P' f' : M.obj) : Prop where
  cf : M.Cofinality μ μ
  lev : levels M μ V
  above : M.mem θ μ
  keeps : M.mem U (M.app V μ)
  includes : M.sub (M.app Tower θ) (M.app V μ)
  arrow : Elementary M (M.app V μ) P' f'
  trans : M.isTrans P'
  eq : ∀ x, M.mem x (M.app Tower θ) → M.app f x = M.app f' x
  original : Raised a₀ α ρ d T j f
  tables : ∃ W' j₀ E' F' H' K l r T' R' G, levels M α W' ∧ M.app W' α = M.app W α ∧
    M.app W' ρ = M.app W ρ ∧ (∀ x, M.mem x (M.app W α) → M.app j₀ x = M.app j x) ∧
    Derived.Extended M (M.app V μ) α W' (M.app j (M.app W α)) j₀ d ρ E' F' H' K l r T' R' P' G f'

theorem Raised.enclose (raised : Raised a₀ α ρ d T j f) (cf : M.Cofinality θ θ)
    (dt : M.mem δ θ) (ad : M.mem α δ) (U : M.obj) :
    ∃ μ V P' f', Envelope a₀ α ρ d T j f U μ V P' f' := by
  obtain ⟨k,o,tk,_,keep⟩ := IU13B1.SmallNames.sufficient_height a₀.ord dt U
  obtain ⟨μ,cm,km⟩ := Derived.regular_room o
  obtain ⟨V,v⟩ := levels.exists_of_ordinal cm.1.1
  obtain ⟨L,b⟩ := v.restrict cm.1.1 km
  have tm := cm.1.1.1 _ km _ tk
  have up (a) (h : M.mem a θ) := cm.1.1.1 _ tm _ h
  have yes := keep L b
  rw [←v.agree b cm.1.1 (below_top km) (at_top _ _)] at yes
  have inc : M.sub (M.app Tower θ) (M.app V μ) := by
    rw [←v.agree a₀.lev cm.1.1 (below_top tm) (at_top _ _)]
    exact v.mono cm.1.1 (at_top _ _) tm
  have rest := raised
  obtain ⟨W',j₀,E',F',H',K,l,r,T',R',P,G,w',top,sup,_,eq,s⟩ := rest
  have da := s.source.cut.1.1.1 _ s.source.below _ s.source.past
  have dm := up _ (a₀.ord.1 _ dt _ (a₀.inc.1.1.1 _ ad _ da))
  obtain ⟨T₁,R₁,P',G₁,f',m⟩ := s.source.outer cm v (fun _ h => inc _ (s.inside _ h)) dm
  exact ⟨μ,V,P',f',cm,v,tm,v.mono cm.1.1 (at_top _ _) km _ yes,inc,m.arrow,m.plane.trans,
    fun _ h => s.stable m a₀.lev cf (a₀.ord.1 _ dt _ a₀.inc.2.1) inc h,raised,
    W',j₀,E',F',H',K,l,r,T₁,R₁,G₁,w',top,sup,eq,m⟩

end NodeCode
end Policies
end Arena
end IU13B1.Neeman
