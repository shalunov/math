import IU13BMountNearDuoSheetReaderSpineSquare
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
open IU13B2.Dyadic
variable {φ ψ : M.obj → Prop} {ℓ : List Formula} {env : Nat → M.obj}

variable {Q₀ X₀ Z₀ : M.obj}

variable {π Q Λ Ψ Δ Ξ : M.obj}
variable (c₁ : Counted M X A B f)
variable (lm : M.Map L M.omega Y) (la : M.mem L A) (ya : M.mem Y A)

theorem injection_lifts (ok : DefaultEmpty M)
    (m : M.Map g D Q) (ne : M.mem a Q) (n : M.Map j D M.omega) (inj : M.InjOn j D) :
    ∃ r, M.Map r M.omega Q ∧ ∀ x, M.mem x D → M.app r (M.app j x) = M.app g x := by
  let rule := fun i y => ∀ x, M.mem x D → M.app j x = i → y = M.app g x
  have code : CodeWith M (fun s => rule (s 1) (s 0)) := by
    unfold rule
    playcode ok
  obtain ⟨R,h⟩ := CodeWith.rel (Q := rule) code M.omega Q
  obtain ⟨r,mr,d⟩ := select h (by
    intro i _
    by_cases z : ∃ x, M.mem x D ∧ M.app j x = i
    · obtain ⟨x,xd,rfl⟩ := z
      refine ⟨_,(m.2 _ xd).1,?_⟩
      intro y yd eq
      rw [inj _ _ yd xd eq]
    exact ⟨a,ne,fun x xd e => (z ⟨x,xd,e⟩).elim⟩)
  exact ⟨r,mr,fun x xd => d _ (n.2 _ xd).1 x xd rfl⟩

theorem lists_map (ok : DefaultEmpty M) (p : LocalStage M P)
    (dp : M.mem D P) (qp : M.mem Q P) (jp : M.mem j P)
    (m : M.Map g D Q) (ne : M.mem a Q) (n : M.Map j D M.omega) (inj : M.InjOn j D) :
    M.mem g P := by
  obtain ⟨r,mr,eq⟩ := injection_lifts ok m ne n inj
  have l := p.loc
  have rp := all_lists_below p.lists (l.trans _ qp) _ mr
  obtain ⟨b,bp,bm,e⟩ := l.compose dp l.nat qp jp rp n mr
  rwa [M.map_ext m bm (fun _ x => (eq _ x).symm.trans (e _ x).symm)]
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

