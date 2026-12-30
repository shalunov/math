import IU13BMountNearDuoSheetReaderLine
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
variable {charts models' labels' charts' : M.obj}
variable {left right : M.obj}

theorem Line.self (L O J : M.obj) (iw : M.mem i M.omega) (id : Ident M (M.app L i) f) :
    Line M L O J i i f := by
  refine ⟨iw,M.adjoin M.empty (M.ordered i f),?_,(M.adjoin_iff _ _ _).mpr (.inr rfl)⟩
  intro j g h
  have eq := ((M.adjoin_iff _ _ _).mp h).resolve_left (M.laws.empty_spec _)
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) eq
  exact ⟨iw,id.1,.inl ⟨rfl,id.2⟩⟩

theorem Line.extend (r : Line M L O J i (M.app O j) g) (jw : M.mem j M.omega)
    (ne : j ≠ i) (nz : j ≠ M.empty) (m : M.Map f (M.app L i) (M.app L j))
    (step : ∀ x, M.mem x (M.app L i) → M.app f x = M.app (M.app J j) (M.app g x)) :
    Line M L O J i j f := by
  obtain ⟨iw,T,h,a⟩ := r
  have sub : M.sub T (M.adjoin T (M.ordered j f)) := fun _ t => (M.adjoin_iff _ _ _).mpr (.inl t)
  refine ⟨iw,M.adjoin T (M.ordered j f),?_,(M.adjoin_iff _ _ _).mpr (.inr rfl)⟩
  intro k b t
  rcases (M.adjoin_iff _ _ _).mp t with old|eq
  · obtain ⟨w,map,q⟩ := h _ _ old
    refine ⟨w,map,q.imp (fun z => z) ?_⟩
    rintro ⟨x,y,u,b',e⟩
    exact ⟨x,y,u,sub _ b',e⟩
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) eq
  exact ⟨jw,m,.inr ⟨ne,nz,g,sub _ a,step⟩⟩

theorem code_line (ok : DefaultEmpty M) (L O J : M.obj) (i j f : Nat) :
    CodeWith M (fun q => Line M L O J (q i) (q j) (q f)) := by
  unfold Line Family
  playcode ok
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

