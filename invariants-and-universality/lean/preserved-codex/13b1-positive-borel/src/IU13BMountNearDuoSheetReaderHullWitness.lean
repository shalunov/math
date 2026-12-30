import IU13BMountNearDuoSheetReaderHullTables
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

def SectionTest (M : ZFCModel.{0}) (A P H : M.obj) :=
  ∀ z, M.mem z H ↔ M.mem z A ∧ M.mem z P

theorem hull_witness (ok : DefaultEmpty M) :
    HullLaw M (fun A => IU13B2.Dyadic.Fragment.Tuples M A →
      ∀ P H, M.mem P A → SectionTest M A P H → Witnesses M P H) := by
  apply ((hull_adjoin M).combine ((hull_tables M).combine (hull_fibre M))).change
  rintro A wa ⟨ad,tables,column⟩ pairs P H pa h n nw V v E gen i hi s m test
  have ea := tables _ _ _ nw pa v E gen
  have sa := hull_rows ok wa pairs ad _ nw s
    ⟨m.1,fun j jn => ⟨((h _).mp (m.2 _ jn).1).1,(m.2 _ jn).2⟩⟩
  obtain ⟨t,te,r,ta⟩ := column _ _ _ _ _ (wa _ nw) pa ea (wa _ (M.omega_ord.1 _ nw _ hi)) sa hi test
  exact ⟨t,te,r,(h _).mpr ⟨ta,(r.2.1.2 _ hi).1⟩⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

