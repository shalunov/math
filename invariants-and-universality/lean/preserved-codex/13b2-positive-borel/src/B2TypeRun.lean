import B2TypeProjection
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}
open IU16410.ZFCModel.Bank13B2 StemCode Rise
variable {π A U D H L R Q K Z P F N W : V.obj}

open IU13B1.Large
variable {δ i j m n d e χ κ z r w t₀ I J E : V.obj}
variable {𝓙 : V.obj → Prop} {N₀ : ZFCModel.{0}}
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Rank.Height IU13B1.NativeProjection
variable {p q r₁ r₂ : V.obj}
variable {j' i' L' E' D' Q' T' U' W' w' H' : V.obj}
open RankSets IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
variable {ℓ θ u₀ v₀ Z₀ : V.obj}

variable {G : SharpEMDecoder V} {a₀ : actualAlphabet V δ} {P₀ I₀ : a₀.ext.obj}

def readsRun (G : SharpEMDecoder V) (a : actualAlphabet V δ)
    (X U D Z κ θ A T : V.obj) (P I : a.ext.obj) :=
  ∀ τ, V.mem τ δ → ∀ n, a.ext.mem n a.ext.omega →
    ∃ i, a.ext.mem i a.ext.omega ∧ a.ext.mem n i ∧
      ∃ ℓ R Y j, ∃ e : localMove V δ a.H Z κ ℓ θ R Y j A,
        V.mem τ ℓ ∧ a.ext.app a.F (a.ext.app I i) = a.emb.j e.issue.record ∧
        a.ext.app P (a.ext.succ i) = a.emb.j ℓ ∧
        (∀ β, V.mem β τ ∨ β = τ → readsType G δ a.H X U D β (V.app e.f T)) ∧
        ∃ r, Elementary V e.T (V.app j A) r ∧
          (∀ x, V.mem x (V.app a.H τ) → V.mem x e.T ∧ V.app r x = x) ∧
          ∀ x, V.mem x A → V.app r (V.app e.f x) = V.app j x

theorem issuerRun.types (r : issuerRun a₀ d L P₀ I₀) (w : moveSystem a₀ Z κ θ d L)
    (t : typeDiagram G δ a₀.H X U D H) (p : jointMark V δ a₀.H H a₀.ρ Z)
    (s : typeStage V δ a₀.H H a₀.ρ κ A T) : readsRun G a₀ X U D Z κ θ A T P₀ I₀ := by
  intro τ k n v
  obtain ⟨b,h⟩ := t.window k
  obtain ⟨μ,m,c⟩ := columnCover.make t.large t.stages a₀.rankMap a₀.onto h.2.1
  obtain ⟨i,g,u,ℓ,R,Y,j,e,b₀,f,q⟩ := r.fair w v m s.small s.trans ⟨κ,s.crit⟩
  have y := c.grow t.stages t.large.1.1 e.issuer.ellδ b₀
  have z := (ord_mem t.large.1.1 e.issuer.ellδ).1 _ y.high _ h.1
  obtain ⟨a,l,w',d'⟩ := s.factor_range p a₀.rankMap e y
  exact ⟨i,g,u,ℓ,R,Y,j,e,z,f,q,s.project p t a₀.rankMap e h y,a,l,
    fun _ x => w' _ (t.stages.mono t.large.1.1 (below_top h.2.1) h.1 _ x),d'⟩

end IU13B2.Dyadic.InternalTree.Loom
