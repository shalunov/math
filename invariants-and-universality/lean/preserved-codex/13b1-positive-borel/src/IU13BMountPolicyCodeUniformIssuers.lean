import IU13BMountPolicyCodeIndexedRead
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

def WithIssuers (a₀ : Materials M δ W θ Tower νL Pool Par) (β g q d y : M.obj) :=
  ∃ a Signed Lq B J,
    typeTruth M (M.app Lq d) (M.app a₀.sats (M.succ β)) g y ∧
    M.Map J (M.app Lq d) (M.app Lq d) ∧ Rule5.MinusCut M (M.app Lq d) J y (M.app B d) ∧
    (∀ p, M.mem p (M.app Lq d) → Minus.Works M M.omega a₀.rawStock a₀.names
      (M.app Tower (M.succ β)) (M.app Tower β) (M.app a₀.sats (M.succ β)) (M.app a₀.sats β)
      a₀.F p (M.app J p)) ∧
    ∀ i, M.mem i δ → ∃ α K R Y j E F H l r,
      TowerRead a₀ β g q d i α a Signed Lq B K R Y j E F H l r ∧
      IndexedRead a₀ β a α Lq B j d y J

theorem BankIssue.uniform (bank : BankIssue a₀ β g q d)
    (cf : M.Cofinality θ θ) (dt : M.mem δ θ) (dd : M.mem d δ) (ina : Inaccessible M d)
    (bt : M.mem (M.succ β) (M.succ θ)) (db : M.mem δ β)
    (gm : M.Map g M.omega (M.app Tower (M.succ β)))
    (lang : LanguageRow a₀ q d C)
    (upper : typeTruth M C (M.app a₀.sats (M.succ β)) g y) :
    WithIssuers a₀ β g q d y := by
  obtain ⟨a,Signed,Lq,B,atIndex⟩ := bank.towers cf dt dd ina
  obtain ⟨_,_,_,_,_,_,_,_,_,_,init⟩ := atIndex d dd
  have eq := lang.unique (init.language _ dd)
  subst C
  obtain ⟨J,jm,cut,work⟩ := init.minus bt db dd gm upper
  refine ⟨a,Signed,Lq,B,J,upper,jm,cut,work,?_⟩
  intro i id
  obtain ⟨α,K,R,Y,j,E,F,H,l,r,h⟩ := atIndex i id
  exact ⟨α,K,R,Y,j,E,F,H,l,r,h,h.indexed dt upper jm cut⟩

end NodeCode
end Policies
end Arena
end IU13B1.Neeman
