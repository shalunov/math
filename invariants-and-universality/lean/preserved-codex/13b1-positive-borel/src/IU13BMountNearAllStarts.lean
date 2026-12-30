import IU13BMountNearAllRanks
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

open IU13B1.NativeGstar.Rule5Mount
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.StemCode IU13B1.NativeProjection
open IU16410.ZFCModel.Bank13B2 IU11121.Forcing IU11121.Extension
variable {κ Tree' Subtype' High' Cap' D' T' E' B' : M.obj}

variable (strong : AllRanks e L E)
include strong

theorem AllRanks.starts (A : M.obj) (wood : Woodin M δ)
    (low : M.mem Tree (M.app Tower νL)) (empty : M.mem (Policies.blank M) Tree) :
    Roots M (OfferedAt e A E) δ := by
  have tree := a₀.lev.mono a₀.ord a₀.anchor (at_top _ _) _ low
  have rank := a₀.lev.ordinals a₀.ord a₀.anchor _ (at_top _ _)
  obtain ⟨g,gm,first,second,_⟩ := Rule5.root_assignment tree rank tree
  have zw := M.laws.infinity.1.1
  have kept : ∀ i, M.mem i M.one → M.mem (M.app g i) (M.app Tower νL) := by
    intro i hi
    have eq := ((M.mem_succ _ _).mp hi).resolve_left (M.laws.empty_spec i)
    rw [eq,map_at gm first]
    exact low
  have sm := Calculus.empty_map M M.two
  have tm := Calculus.empty_map M M.omega
  obtain ⟨ζ,zd,cut⟩ := e.threshold zw sm tm
  intro x xd
  obtain ⟨l,ld,zl,xl⟩ := IU13B1.Dom.above_both a₀.inc zd xd
  obtain ⟨τ,u,lt,td,ut,ud,ua,el,truth⟩ := strong.issue wood a₀.anchor a₀.high zw gm
    (Calculus.empty_map M M.empty) ⟨first,fun _ _ h => (M.laws.empty_spec _ h).elim,second⟩ kept ld
  have ot := ord_mem a₀.inc.1.1 td
  obtain ⟨_,rm⟩ := a₀.lev.1
  refine ⟨τ,u,ot.1 _ lt _ xl,td,ut,ud,ua,el,(e.root _).mpr
    ⟨ut,_,_,_,_,_,g,rfl,(rm.2 _ a₀.anchor).2,(a₀.satMap.2 _ a₀.anchor).2,
      (e.lm.2 _ ut).2,(e.pm.2 _ ut).2,ua,gm,first,second,truth⟩,?_⟩
  exact (e.current zw sm tm a₀.anchor a₀.high gm truth).mpr
    ⟨cut _ _ (ot.1 _ lt _ zl) ut ud _ ua (fun _ h => below_top h),
     (blank_test gm).mpr (by rw [map_at gm first]; exact empty)⟩

end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
