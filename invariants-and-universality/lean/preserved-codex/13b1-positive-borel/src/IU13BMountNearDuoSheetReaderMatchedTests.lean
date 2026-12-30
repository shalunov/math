import IU13BMountNearDuoSheetReaderTestIndexes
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
variable {Λ Ψ Δ Ξ Φ Φ' Ω' Υ P₀ Q X₀ Y₀ A₀ B₀ Q₀ W₁ R₀ U₀ V₀ Y' : M.obj}

def PairedTest (M : ZFCModel.{0}) (n X Y U V D E : M.obj) :=
  ∀ H, Closed M n X Y U V H → M.atPair H D E

theorem PairedTest.parts (c : codes M n X U) (b : codes M n Y V)
    (a : PairedTest M n X Y U V D E) : M.sub D U ∧ M.sub E V := by
  obtain ⟨_,p⟩ := M.cartesian (M.power U) (M.power V)
  obtain ⟨_,_,d,e,h⟩ := (p _).mp (a _ (full_product_is_closed c b p))
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) h
  exact ⟨(M.laws.power_spec _ _).mp d,(M.laws.power_spec _ _).mp e⟩

theorem PairedTest.same (nw : M.mem n M.omega) (c : codes M n X U)
    (a : PairedTest M n X X U U D E) : D = E := by
  obtain ⟨f,id⟩ := ident M X
  obtain ⟨du,eu⟩ := a.parts c c
  have agree s (su : M.mem s U) : M.mem s D ↔ M.mem s E := by
    refine id.elementary.2.2 n nw _ _ c c D E a s s su su ?_
    exact fun i ii => (id.2 _ (((c _).mp su).2 i ii).1).symm
  exact M.laws.ext _ _ fun s =>
    ⟨fun sd => (agree _ (du _ sd)).mp sd,fun se => (agree _ (eu _ se)).mpr se⟩

theorem PairedTest.indexed (nw : M.mem n M.omega) (c : codes M n X U) (b : codes M n Y V)
    (a : PairedTest M n X Y U V D E) (ix : Calculus.TruthCodes M P Y B I) :
    ∃ k, M.mem k B ∧ M.atPair I k (M.ordered n E) := by
  obtain ⟨F,_,_,_,s⟩ := CopyTable.aligned_of_least c b b a
  obtain rfl := PairedTest.same nw b s
  obtain ⟨k,e⟩ := (ix.complete _ _ _ nw b).mp s
  exact ⟨_,(ix.typed _ _ _ e).1,e⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

