import IU13BMountNearDuoSheetReaderCodeSections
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
variable {τ₀ w₀ models labels N : M.obj} {r₂ r₃ : Loom.GStarRound M}

theorem SliceTable.unique (s₀ : SliceTable M X P j d ρ E)
    (s₁ : SliceTable M X P j d ρ F) : E = F := by
  obtain ⟨I,J,a,b,m⟩ := s₀.table
  obtain ⟨I',J',a',b',m'⟩ := s₁.table
  have e : I = I' := M.laws.ext _ _ fun _ => (a _).trans (a' _).symm
  have e' : J = J' := M.laws.ext _ _ fun _ => (b _).trans (b' _).symm
  subst I' J'
  apply M.map_ext m m'
  intro S h
  obtain ⟨sx,sd⟩ := (a _).mp h
  exact M.laws.ext _ _ fun z => (s₀.read S sx sd z).trans (s₁.read S sx sd z).symm

theorem unique_read {T R' : M.obj}
    (left : M.Rel T T R (fun p q => ShortExtenderRead M F p q false))
    (right : M.Rel T T R' (fun p q => ShortExtenderRead M F p q false)) :
    R = R' := by
  have sub {A B} (r : M.Rel T T A (fun p q => ShortExtenderRead M F p q false))
      (s : M.Rel T T B (fun p q => ShortExtenderRead M F p q false)) : M.sub A B := by
    intro z zs
    obtain ⟨p,q,pt,qt,rfl⟩ := r.1 _ zs
    exact (s.2 _ _ pt qt).mpr ((r.2 _ _ pt qt).mp zs)
  exact M.laws.ext _ _ fun _ => ⟨sub left right _,sub right left _⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

