import IU13BMountNearStock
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

theorem named (a₀ : Materials M δ W θ Tower νL Pool Par) (Tree Subtype High Cap : M.obj) :
    ∃ e : Equipped a₀ Tree Subtype High Cap, ExactNames e := by
  obtain ⟨T,D,A,B,sub,dm,am,pm,succ,tokens,identity⟩ := product_stock M (M.app W δ) δ a₀.codes
  obtain ⟨Languages,lm,language⟩ := Rule5.original_rank_languages a₀.stages a₀.codes
  obtain ⟨L,la,entries⟩ := Rule5.original_token_language (F := a₀.free) dm am lm
  obtain ⟨Elastic,tables⟩ := rule5_dcp_tables (Free := a₀.free) (Largest := a₀.largest)
    (Inside := a₀.inside) (Inacc := a₀.inacc) (Stretch := a₀.stretch) dm am pm succ
  obtain ⟨Roots,roots⟩ := Rule5.root_registry M T Tree νL Tower a₀.sats L A B
  obtain ⟨Cells,Pairs,Real,Exceeds,cells,pairs,real,ext⟩ :=
    native_rule6_rank_tables M T (M.succ θ) (M.app Tower θ) Tower A D L B a₀.sats
  let atoms : Loom.GStarAtoms M :=
    ⟨M.two,T,A,D,Elastic,Roots,Exceeds,Subtype,High,Cap,NativeGstar.ActualPayloadNode M B a₀.marks⟩
  have rows : ∀ u d q, M.mem u T → M.atPair D u d → M.atPair A u q →
      LanguageRow a₀ q d (M.app L u) := by
    intro u d q ut ud uq p
    exact (entries _ _ _ ut ud uq p).trans
      (and_congr (language _ (pair_domain dm ud).2 p) Iff.rfl)
  refine ⟨⟨atoms,B,L,Cells,Pairs,Real,tables,cells,pairs,real,ext,roots,am,pm,
    fun _ _ _ => Iff.rfl,tokens,la,rows,dm,rfl,rfl,rfl,rfl,sub,succ⟩,?_⟩
  intro u d q ut ud ua
  have eq := identity u ut
  rw [map_at dm ud,map_at am ua] at eq
  exact eq

end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
