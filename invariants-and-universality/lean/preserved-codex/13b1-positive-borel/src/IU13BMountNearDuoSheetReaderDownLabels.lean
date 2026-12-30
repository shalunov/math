import IU13BMountNearDuoSheetReaderDownDomains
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
variable {κ : M.obj}
variable (core : FiniteCore M Y) (rise : Elementary M Y X σ) (tx : M.isTrans X)
variable (ky : M.mem κ Y) (ry : M.mem ρ Y) (ey : M.mem E Y) (fy : M.mem F Y)
variable (hy : M.mem H Y) (bookY : M.mem K Y) (dy : M.mem D Y)

def BothLabels (M : ZFCModel.{0}) (X ρ F l r : M.obj) :=
  ∀ a, M.mem a ρ → ∀ b, M.mem b ρ → ∃ d, M.mem d ρ ∧
    ∃ A, M.mem A X ∧ ∃ B, M.mem B X ∧
    M.atPair F l A ∧ M.atPair F r B ∧ M.atPair A d a ∧ M.atPair B d b

theorem ci_both_labels : Scope.codesIn
    (fun M P q => BothLabels M P (q 0) (q 1) (q 2) (q 3)) :=
  ciBall 0 (ciBall 1 (ciBex 2 (ciSome (ciSome
    (ciAnd (ciEntry 6 7 1) (ciAnd (ciEntry 6 8 0) (ciAnd (ciEntry 1 2 4) (ciEntry 0 2 3))))))))

include core rise tx ky ry ey fy in
theorem decoder_down (ly : M.mem l Y) (rl : M.mem r Y)
    (src : Decoder M X (M.app σ κ) (M.app σ ρ) (M.app σ E) (M.app σ F)
      (M.app σ l) (M.app σ r)) : Decoder M Y κ ρ E F l r := by
  have fx := (rise.1.2 _ fy).1
  have cover : BothLabels M X (M.app σ ρ) (M.app σ F) (M.app σ l) (M.app σ r) := by
    intro a ax b bx
    obtain ⟨d,A,B,dr,h,k,p,q⟩ := src.cover a b ax bx
    exact ⟨d,dr,A,edge_mem tx fx h,B,edge_mem tx fx k,h,k,p,q⟩
  let row : Nat → M.obj := push ρ (push F (push l (fun _ => r)))
  have ok : ∀ n, M.mem (row n) Y := push_read ry (push_read fy (push_read ly (fun _ => rl)))
  have got : BothLabels M Y ρ F l r :=
    (transport_local ci_both_labels rise core.trans tx 3 row rl (fun n _ => ok n)).mpr cover
  have full : M.atPair E κ ρ :=
    (transport_local (ciEntry 0 1 2) rise core.trans tx 2 (push E (push κ (fun _ => ρ))) ry
      (fun n _ => push_read ey (push_read ky (fun _ => ry)) n)).mpr src.full
  refine ⟨ly,rl,map_down rise tx core.trans ky ky ly src.fst,
    map_down rise tx core.trans ky ky rl src.snd,full,?_⟩
  intro a b ar br
  obtain ⟨d,dr,A,_,B,_,p⟩ := got a ar b br
  exact ⟨d,A,B,dr,p⟩

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman


