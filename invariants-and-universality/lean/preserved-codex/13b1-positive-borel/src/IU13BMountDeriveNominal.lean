import IU13BMountDeriveShort
import RelayAlignedCanonicalNative
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.SyntaxAll
variable {M : ZFCModel.{0}} {P H X Y n V s t i j A D E F C I K g : M.obj}
variable {κ Λ ρ σ Q L Z W U B l r u w v : M.obj}
variable {S T : M.obj}
variable {G J μ p q x y a z : M.obj}
variable {N R G₀ T₀ R₀ π α e : M.obj}

open RankSets
variable {θ β f h b c A' R' W' N' p' q' : M.obj}

variable {O q₀ f₀ c₀ k k' s' H' X' Y' j' φ : M.obj}

namespace Derived
variable {I' J' D' C' B' d m a' b' n' δ γ : M.obj}
open IU13B1.RankClock
variable {Signed Ambient Wr : M.obj}
open IU16410.ZFCModel.Bank13B2 IU13B2.Dyadic.StemCode
variable {D₀ : ZFCModel.{0}}

/-- The issuer and quotient come from the selected move, before the inclusion is
chosen. Both charts and the reading use these very objects. -/
def Edge (M : ZFCModel.{0}) (δ W θ κ ρ Signed K R Y j A T f : M.obj) :=
  NominalIssuer M δ W Signed κ ρ θ A R Y j ∧
  M.isTrans T ∧ Elementary M A T f ∧
  (∃ I K' Z V E₁ E₂ G W₀ q,
    NominalShortEdge M κ ρ A j I K' Z V E₁ E₂ G W₀ q T f ∧
    ∀ n, M.mem n M.omega → ∀ N₁ N₂ I₀ U, Arity M κ ρ j N₁ N₂ I₀ U K →
      ∀ D, M.sub D (M.app N₁ n) → ∀ z, M.mem z I → M.Map z n ρ →
        (M.mem z (M.app K (M.ordered n D)) ↔ M.mem z (M.app E₁ D))) ∧
  ∀ {D₀ : ZFCModel.{0}} (e : Inclusion M D₀),
    ∃ c k, Elementary D₀ (e.j A) (e.j (M.app j A)) c ∧ D₀.sub c (e.j j) ∧
      Elementary D₀ (e.j T) (e.j (M.app j A)) k ∧
      (∀ x, D₀.mem x (e.j A) → D₀.app k (D₀.app (e.j f) x) = D₀.app c x) ∧
      (∀ u, D₀.Map u (e.j A) (e.j (M.app j A)) → D₀.sub u (e.j j) → u = c) ∧
      NominalOldStep e A T f (e.j (M.app j A)) c

theorem Selected.edge
    (s : Selected M Ambient δ W θ κ ρ Signed L B K R Y j E F H)
    (a : Inaccessible M δ) (v : levels M δ W) (cf : M.Cofinality θ θ)
    (dt : M.mem δ θ) (kd : M.mem κ δ) (k : Inaccessible M κ)
    (kr : M.mem κ ρ) (rd : M.mem ρ δ)
    (ax : M.mem A (M.app W δ)) (tr : M.isTrans A) (a₀ : M.mem b A) :
    ∃ T f, Edge M δ W θ κ ρ Signed K R Y j A T f := by
  obtain ⟨I,O,N,D,P,Z,L',J,Q,S,T,C,B',f,o,K',Z',V,E₁,E₂,G,W₀,q,c,read⟩ :=
    s.short a v cf dt kd k kr rd ax tr a₀
  have issuer : NominalIssuer M δ W Signed κ ρ θ A R Y j :=
    ⟨a,v,kd,k.2.1,kr,rd,cf.1.1,dt,s.height,s.trans,s.arrow,s.fixed,s.jump,s.inside,
      s.agreement,ax,b,a₀⟩
  have edge := actual_aligned_nominal a v cf.1.1 dt ax o c
  refine ⟨T,f,issuer,o.target,o.arrow,⟨_,_,_,_,_,_,_,_,_,edge,read⟩,?_⟩
  intro D₀ e
  exact actual_aligned_issuer e issuer tr o.target o.arrow.1 edge
end Derived
end IU13B1.Neeman
