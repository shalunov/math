import IU13BMountNearDuoSheetReaderLayerSwap
import IU13BMountNearDuoSheetReaderCodeSections
import IU13BMountNearDuoSheetReaderSliceUnique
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
def Registration (M : ZFCModel.{0}) (C P j τ ρ E F H S : M.obj) :=
  ∃ I J V Z, M.Product τ τ I ∧ M.Product ρ ρ J ∧ M.Product I τ V ∧ M.Product J ρ Z ∧
    SliceTable M C P j τ ρ E ∧ SliceTable M C P j I J F ∧ SliceTable M C P j V Z H ∧
    LayerRead M C j ρ S

theorem code_registration (ok : DefaultEmpty M) (C P j τ ρ E F H S : Nat) :
    CodeWith M (fun q => Registration M (q C) (q P) (q j) (q τ) (q ρ) (q E) (q F) (q H) (q S)) := by
  unfold Registration Sets.Product
  playcode ok
  all_goals first | apply code_slice_table ok | apply code_layer_read ok

theorem Registration.recover {E' F' H' S' : M.obj}
    (kit : Derived.LocalKit M P C Y j τ ρ I J V Z E' F' H')
    (layer : LayerRead M C j ρ S') (tab : SourceTables M P τ ρ E' F' H' S' l t)
    (reg : Registration M C P j τ ρ E F H S) (sp : M.mem S P) :
    SourceTables M P τ ρ E F H S l t := by
  obtain ⟨I',J',V',Z',a,b,c,d,e,f,h,r⟩ := reg
  have i : I' = I := M.laws.ext _ _ fun _ => (a _).trans (kit.sq _).symm
  have u : J' = J := M.laws.ext _ _ fun _ => (b _).trans (kit.sq' _).symm
  subst I' J'
  have v : V' = V := M.laws.ext _ _ fun _ => (c _).trans (kit.tri _).symm
  have z : Z' = Z := M.laws.ext _ _ fun _ => (d _).trans (kit.tri' _).symm
  subst V' Z'
  rw [e.unique kit.unary,f.unique kit.pair,h.unique kit.row]
  exact replace_layer layer r tab sp

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman


