import IU13BMountNearDuoSheetReaderCross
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
theorem current_tuple (tr : M.isTrans U) (hm : M.Map h M.omega U)
    (kw : M.mem k M.omega) (ind : Indexed M k h) (node : Current.NodeAt M k s t h)
    (last : M.app h (M.succ k) = β) :
    ∃ S X, M.mem S U ∧ M.mem (M.ordered (M.ordered s t) X) S ∧
      M.Map X k U ∧ Slots M M.empty S X k β h := by
  obtain ⟨S,X,sh,slots,hit⟩ := node
  have read (i) (ik : M.mem i k) :
      ∃ x, M.mem x U ∧ M.atPair X i x ∧ M.app h (M.succ i) = M.ordered i x := by
    obtain ⟨x,eq⟩ := ind _ ik
    obtain ⟨val,cell⟩ := hm.2 _ (M.laws.infinity.1.2 _ (M.omega_ord.1 _ kw _ ik))
    rw [eq] at val cell
    exact ⟨x,(ordered_parts tr val).2,(slots _).mpr ⟨i,ik,cell⟩,eq⟩
  have single (i) (ik : M.mem i k) (x) (ix : M.atPair X i x) : M.app X i = x := by
    apply Val.read
    refine ⟨ix,?_⟩
    intro z iz
    obtain ⟨j,jk,jz⟩ := (slots _).mp iz
    obtain ⟨y,_,_,hy⟩ := read _ jk
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) (hy.symm.trans (map_at hm jz))
    obtain ⟨l,lk,lx⟩ := (slots _).mp ix
    obtain ⟨v,_,_,hv⟩ := read _ lk
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) (hv.symm.trans (map_at hm lx))
    exact (ordered_inj (M := M) (hy.symm.trans hv)).2
  have xm : M.Map X k U := by
    constructor
    · intro z zx
      obtain ⟨i,ik,iz⟩ := (slots _).mp zx
      obtain ⟨x,_,ix,eq⟩ := read _ ik
      exact ⟨i,ik,by rw [single i ik x ix,←eq,map_at hm iz]⟩
    intro i ik
    obtain ⟨x,xu,ix,_⟩ := read _ ik
    rw [single i ik x ix]
    exact ⟨xu,ix⟩
  exact ⟨S,X,(pair_domain hm sh).2,hit,xm,slots_iff.mpr
    (indexed_tuple ind hm kw xm (map_at hm sh) last slots)⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
