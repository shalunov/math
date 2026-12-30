import IU13BMountPolicyCodeCutSubsets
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

namespace Cut
open Rule5 Rule5.Scope
theorem close_family (sx : codes M n X S) (ry : codes M n Y R)
    (xu : M.sub X U) (yu : M.sub Y U)
    (nu : M.mem n U) (a₁ : Stock M U S PS) (a₂ : Stock M U R PR)
    (family : Rule5.Scope.Family M U n S R PS PR H) :
    ∃ F, Closed M n X Y S R F ∧
      ∀ d e, M.atPair F d e → M.mem d PS ∧ M.mem e PR ∧ M.atPair H d e := by
  obtain ⟨F,rel,c⟩ := least_scoped_family M U n S R PS PR
  have sub (d e : M.obj) (de : M.atPair F d e) : M.mem d PS ∧ M.mem e PR := by
    obtain ⟨_,_,a,b,eq⟩ := rel.1 _ de
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) eq
    exact ⟨a,b⟩
  refine ⟨F,⟨?_,?_,?_,?_⟩,?_⟩
  · intro i j ni nj d e pair
    have iu := a₁.tr _ nu _ ni
    have ju := a₁.tr _ nu _ nj
    rcases pair with ⟨a,b⟩|⟨a,b⟩
    · obtain ⟨dp,l⟩ := scoped_eq sx xu ni nj a
      obtain ⟨ep,r⟩ := scoped_eq ry yu ni nj b
      exact c.1 _ (a₁.equal iu ju dp l) _ (a₂.equal iu ju ep r) _ ni _ nj (.inl ⟨l,r⟩)
    obtain ⟨dp,l⟩ := scoped_mem sx xu ni nj a
    obtain ⟨ep,r⟩ := scoped_mem ry yu ni nj b
    exact c.1 _ (a₁.member iu ju dp l) _ (a₂.member iu ju ep r) _ ni _ nj (.inr ⟨l,r⟩)
  · intro d e de l r a b
    obtain ⟨dp,ep⟩ := sub _ _ de
    exact c.2.1 _ dp _ ep l (a₁.neg dp a)
      r (a₂.neg ep b)
      de (fun _ _ => a _) (fun _ _ => b _)
  · intro d e l r de lr p q a b
    obtain ⟨dp,ep⟩ := sub _ _ de
    obtain ⟨lp,rp⟩ := sub _ _ lr
    exact c.2.2.1 _ dp _ ep _ lp _ rp _ (a₁.conj dp lp a)
      _ (a₂.conj ep rp b) de lr (fun _ _ => a _) (fun _ _ => b _)
  · intro i ni d e de l r a b
    obtain ⟨dp,ep⟩ := sub _ _ de
    obtain ⟨lp,x⟩ := scoped_project sx xu ((M.laws.power_spec _ _).mpr (a₁.sub dp)) a
    obtain ⟨rp,y⟩ := scoped_project ry yu ((M.laws.power_spec _ _).mpr (a₂.sub ep)) b
    have iu := a₁.tr _ nu _ ni
    exact c.2.2.2 _ dp _ ep _ (a₁.proj nu iu dp lp x) _ (a₂.proj nu iu ep rp y) _ ni de x y
  intro d e de
  obtain ⟨dp,ep⟩ := sub _ _ de
  exact ⟨dp,ep,(rel.2 _ _ dp ep).mp de _ family⟩
end Cut
end NodeCode
end Policies
end Arena
end IU13B1.Neeman
