import IU13BMountNearDuoSheetReaderReadCarrier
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
variable {Q E₁ E₂ E₃ κ σ₁ φ : M.obj}
variable (edge : Plane M X κ ρ E₁ E₂ E₃ T R Y G)
variable (const : Constants M X κ G M.omega Y g) (wr : M.mem M.omega ρ)
variable (gr : Wider M X δ b) (cut : RegularCut M X b H Q)
variable (wb : M.mem M.omega b) (kb : M.mem κ b)

include edge const wr gr cut wb kb in
theorem Wider.carrier (tr : M.isTrans (M.app g Q)) :
    ∃ U J G', LowTerms M X κ Q ρ E₁ U ∧ Carrier M Q κ ρ E₁ E₂ U J (M.app g Q) G' ∧
      ∀ p, M.mem p U → M.app G' p = M.app G p := by
  obtain ⟨U,low⟩ := low_terms M X κ Q ρ E₁
  have sub := low_sub edge.terms low (edge.loc.trans _ cut.inner)
  have eq := edge.window cut.inner wr (const.values _ cut.inner)
  obtain ⟨G',m,onto,agree⟩ := chart_map edge.map sub (B := M.app g Q) (by
    intro x
    rw [eq]
    exact exists_congr fun _ => and_congr (low _).symm Iff.rfl)
  obtain ⟨J,c⟩ := read_carrier (F := E₂) (gr.terms cut edge.loc wb kb low) m onto tr (by
    intro p q pu qu
    rw [agree _ pu,agree _ qu]
    exact (edge.edge _ _ (sub _ pu) (sub _ qu)).symm)
  exact ⟨U,J,G',low,c,agree⟩

include edge const wr gr cut wb kb in
theorem Wider.constants (low : LowTerms M X κ Q ρ E₁ U)
    (carrier : Carrier M Q κ ρ E₁ E₂ U J (M.app g Q) f)
    (agree : ∀ p, M.mem p U → M.app f p = M.app G p)
    (m : M.Map k Q (M.app g Q)) (same : ∀ x, M.mem x Q → M.app k x = M.app g x) :
    Constants M Q κ f M.omega (M.app g Q) k := by
  refine ⟨m,?_⟩
  intro x xq
  obtain ⟨z,zx,zm,v,_,rfl,a⟩ := const.values _ (edge.loc.trans _ cut.inner _ xq)
  have n : M.Map z κ Q := ⟨zm.1,fun i ik =>
    ⟨(map_at zm (v i ik)).symm ▸ xq,(zm.2 i ik).2⟩⟩
  have typed : PartialFunctionOn M κ Q z κ := ⟨fun _ q => q,LevyGraph.of_map n⟩
  have pu := (low _).mpr ⟨z,M.omega,κ,ρ,zx,wr,typed,edge.full,wr,rfl⟩
  refine ⟨z,gr.partial cut edge.loc wb kb zx typed,n,v,_,rfl,?_⟩
  rw [same _ xq,←map_at edge.map a,←agree _ pu]
  exact (carrier.map.2 _ pu).2

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
