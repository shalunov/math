import IU13BMountNearDuoSheetReaderRegStock
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU13B1.RankClock IU13B1.RankClock.Rule5 IU13B1.RankClock.Rule5.Frame
open IU13B1.RankClock.Rule5.Scope
namespace Arena.Policies.NodeCode.Witness
set_option maxHeartbeats 45000000
set_option maxRecDepth 16000
variable {M : ZFCModel.{0}} {δ W θ Tower νL Pool Par Tree Subtype High Cap : M.obj}
variable {a₀ : Materials M δ W θ Tower νL Pool Par} {e : Equipped a₀ Tree Subtype High Cap}
variable {α β η τ d n k q B U V A C T D F Z S L R w p x y a b c f u t s g i m h G K j r : M.obj}

variable {νH X v Γ ρ μ E P P' f' C₀ J z Clock : M.obj}
variable {a₁ : Materials M δ W θ Tower νL (M.app W δ) M.empty}
variable {e₁ : Equipped a₁ Tree Subtype High Cap} {r₁ : IU13B2.Dyadic.InternalTree.Loom.GStarRound M}

variable {p₀ : Policy e₁ Clock νH} {h₀ Worlds : M.obj}
open IU13B2.Dyadic.InternalTree

open IU13B1.NativeGstar
variable {σ old args ξ base y₀ l Nxt raw Lab Space : M.obj}


namespace Near
variable {Small Low Ω Zero One Two Three Four Five Six Seven Var namedδ Raw EncName Vt : M.obj}
namespace Branch

namespace Duo
open Rule5.Frame Rule5.Frame.Uniform
variable {W₀ z₀ z₁ k₀ b₀ : M.obj}
namespace Sheet
variable {Catalog Table : M.obj}
namespace Reader
variable {H I Y J W' O E₀ I₀ flag want : M.obj}
variable {N : M.obj}

def AgreementTests (M : ZFCModel.{0}) (U δ A τ j L ρ i : M.obj) :=
  ∀ H, M.mem H A → ∀ I, M.mem I A → RegisterAt M A τ H I →
    Overlap M U δ H I j L ρ i ∧ RegistersInside M U ρ j I

theorem agreementTests_code (δ A τ j L ρ i : Nat) :
    Scope.codesIn (fun M U r => AgreementTests M U (r δ) (r A) (r τ) (r j) (r L) (r ρ) (r i)) := by
  exact Scope.changeCode (Scope.ciBall A (Scope.ciBall (A+1) (Scope.ciImp
    (registerAt_code (A+2) (τ+2) 1 0) (Scope.ciAnd (overlap_code (δ+2) 1 0 (j+2) (L+2) (ρ+2) (i+2))
      (registersInside_code (ρ+2) (j+2) 0))))) (fun _ _ _ => Iff.rfl)

theorem Landed.ranks (land : Landed M X P C Y j d ρ K l t L N g)
    (stock : RegStock M X δ) (tx : M.isTrans X)
    (db : M.mem d β) (bd : M.mem β δ) (ina : RankInaccessibleAt M X β)
    (cx : M.mem C X) (wc : WideRank M X β C)
    (arrow : RelativeMap M C B Y j d ρ L l t)
    (oρ : M.Ordinal ρ)
    (tests : AgreementTests M P δ C d j L ρ i) :
    ∃ α A D, PairRanks M δ i P N L ρ α A D := by
  obtain ⟨H,hc,I,ic,rec₀,reg⟩ := stock _ bd ina _ cx wc _ db
  obtain ⟨ov,vis⟩ := tests _ hc _ ic rec₀
  obtain ⟨α,ad,ia,ar,A,ap,D,dp,wa,wd,p,pl,q,ql,rfl,rfl,G,_,S,sp,jg,js,hit,pg,qg⟩ := ov
  have law := lift_register land.arrow tx land.trans (tx _ cx _ rec₀.2.1.1)
    (tx _ cx _ hc) (tx _ cx _ ic) reg
  have al := arrow.region _ ar
  have az := land.shared _ (ordered_parts arrow.closure pl).2
  have dz := land.shared _ (ordered_parts arrow.closure ql).2
  have ai := vis _ sp js _ ar hit
  rw [← map_at arrow.elem.1 jg] at pg qg
  rw [← map_at arrow.elem.1 js] at hit
  have ra := law _ (land.jump _ ar)
  have rd := law _ (land.jump _ (oρ.1 _ ar _ ia))
  exact ⟨α,A,D,ia,ar,ad,ai,ra.1.mp ((land.read _ ic _ al).mpr hit),
    (ordered_parts arrow.closure pl).2,ap,az,wa,(ra.2 _ az).mp ((land.read _ hc _ pl).mpr pg),
    (ordered_parts arrow.closure ql).2,dp,dz,wd,(rd.2 _ dz).mp ((land.read _ hc _ ql).mpr qg)⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

