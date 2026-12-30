import IU13BMountPolicyCodeRegularTwins
import IU13BMountIssuerTables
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
structure TowerRead (a₀ : Materials M δ W θ Tower νL Pool Par)
    (β g q d i α a Signed Lq B K R Y j E F H l r : M.obj) : Prop where
  fromIndex : M.mem i α
  below : M.mem α δ
  past : M.mem d α
  regular : Inaccessible M α
  padded : NativePaddedDcpPrefix M (M.app Tower β) M.omega M.empty q g a
  language : ∀ t, M.mem t δ → LanguageRow a₀ q t (M.app Lq t)
  row : ∀ t, M.mem t δ → typeTruth M (M.app Lq t) (M.app a₀.sats β) a (M.app B t)
  bounded : M.sub Signed (M.app W δ)
  strong : StrongBelow M δ Signed d
  lower : Rule5.DerivedLowerAt M (M.app Tower (M.succ β)) δ W θ d i α Signed Lq B K
  source : Derived.Selected M (M.app Tower (M.succ β)) δ W θ d α Signed Lq B K R Y j E F H
  tables : SourceTables M (M.app W δ) d α E F H K l r
  issue : ∀ A, M.mem A (M.app W δ) → M.isTrans A → (∃ b, M.mem b A) →
    ∃ T f, Derived.Edge M δ W θ d α Signed K R Y j A T f

theorem BankIssue.towers (bank : BankIssue a₀ β g q d)
    (cf : M.Cofinality θ θ) (dt : M.mem δ θ) (dd : M.mem d δ) (ina : Inaccessible M d) :
    ∃ a Signed Lq B, ∀ i, M.mem i δ → ∃ α K R Y j E F H l r,
      TowerRead a₀ β g q d i α a Signed Lq B K R Y j E F H l r := by
  obtain ⟨a,L,Lq,B,Signed,cut,full,clip,rows,sub,st,moves⟩ := bank
  refine ⟨a,Signed,Lq,B,?_⟩
  intro i id
  obtain ⟨α,K,ia,ad,da,ai,_,_,q⟩ := moves _ id
  have ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,z⟩ := q
  obtain ⟨R,Y,j,E,F,H,sel⟩ := Derived.selected_tower a₀.inc a₀.stages cf dt dd ad da ina.2.1 z
  obtain ⟨l,r,tables⟩ := sel.finite.tables a₀.inc a₀.stages dd ina ai
  refine ⟨α,K,R,Y,j,E,F,H,l,r,ia,ad,da,ai,cut,?_,rows,sub,st,q,sel,tables,?_⟩
  · intro t td p
    rw [clip _ td,full _ td]
  rintro A ax tr ⟨b,ba⟩
  exact sel.edge a₀.inc a₀.stages cf dt dd ina da ad ax tr ba
end NodeCode
end Policies
end Arena
end IU13B1.Neeman
