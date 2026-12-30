import IU13BMountNearDuoSheetReaderChartCode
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

def probe (M : ZFCModel.{0}) (X f h i models labels charts : M.obj) (r : Loom.GStarRound M) :=
  M.ordered X (M.ordered f (M.ordered h (M.ordered i (M.ordered models
    (M.ordered labels (M.ordered charts (Loom.packet r)))))))

def Charted (p₀ : Policy e₁ Clock νH) (I₀ E₀ Γ Catalog d Z τ₀ w₀ X f h₀ i models labels charts : M.obj)
    (r : Loom.GStarRound M) :=
  Recorded p₀ I₀ E₀ Γ Catalog d Z τ₀ w₀ X f h₀ r i models labels ∧
  ChartHistory p₀ Γ Catalog d Z f h₀ r.n i models labels charts

theorem probe_unique {X' f' h' i' : M.obj}
    (eq : probe M X f h i models labels charts r₁ = probe M X' f' h' i' models' labels' charts' r₂) :
    X = X' ∧ f = f' ∧ h = h' ∧ i = i' ∧ models = models' ∧ labels = labels' ∧
      charts = charts' ∧ r₁ = r₂ := by
  unfold probe at eq
  obtain ⟨a,e⟩ := ordered_inj (M := M) eq
  obtain ⟨b,e⟩ := ordered_inj (M := M) e
  obtain ⟨c,e⟩ := ordered_inj (M := M) e
  obtain ⟨d,e⟩ := ordered_inj (M := M) e
  obtain ⟨g,e⟩ := ordered_inj (M := M) e
  obtain ⟨j,e⟩ := ordered_inj (M := M) e
  obtain ⟨k,e⟩ := ordered_inj (M := M) e
  exact ⟨a,b,c,d,g,j,k,Loom.packet_inj e⟩

theorem code_charted (ok : DefaultEmpty M) (p₀ : Policy e₁ Clock νH)
    (I₀ E₀ Γ Catalog d Z τ₀ w₀ : M.obj) (X f h i models labels charts n l k t u w x s : Nat) :
    CodeWith M (fun q => Charted p₀ I₀ E₀ Γ Catalog d Z τ₀ w₀ (q X) (q f) (q h) (q i)
      (q models) (q labels) (q charts) ⟨q n,q l,q k,q t,q u,q w,q x,q s⟩) :=
  (code_recorded ok p₀ I₀ E₀ Γ Catalog d Z τ₀ w₀ X f h n l k t u w x s i models labels).both
    (code_history ok p₀ Γ Catalog d Z f h n i models labels charts)
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

