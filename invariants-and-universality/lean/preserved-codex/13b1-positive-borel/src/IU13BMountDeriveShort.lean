import IU13BMountDeriveIssuer
import RelaySelectedShortSquaresNative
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

theorem Selected.short
    (s : Selected M Ambient δ W θ κ ρ Signed L B K R Y j E F H)
    (a : Inaccessible M δ) (v : levels M δ W) (cf : M.Cofinality θ θ)
    (dt : M.mem δ θ) (kd : M.mem κ δ) (k : Inaccessible M κ)
    (kr : M.mem κ ρ) (rd : M.mem ρ δ)
    (ax : M.mem A (M.app W δ)) (tr : M.isTrans A) (a₀ : M.mem b A) :
    ∃ I O N D P Z L' J Q S T C B' f,
      SelectedOriginal M (M.app W δ) Signed κ ρ θ A R Y j I O N D P Z L' J Q S T C B' f ∧
      ∃ K' Z' V E₁ E₂ G W₀ q,
        SelectedShortCarrier M (M.app W δ) κ A I D S Q B' T f j K' Z' V E₁ E₂ G W₀ q ∧
        ∀ n, M.mem n M.omega → ∀ N₁ N₂ I₀ U, Arity M κ ρ j N₁ N₂ I₀ U K →
          ∀ D, M.sub D (M.app N₁ n) → ∀ z, M.mem z I → M.Map z n ρ →
            (M.mem z (M.app K (M.ordered n D)) ↔ M.mem z (M.app E₁ D)) := by
  obtain ⟨I,O,N,D,P,Z,L',J,Q,S,T,C,B',f,orig⟩ := s.predecessor a v cf dt kd k kr rd ax tr a₀
  obtain ⟨K',Z',V,E₁,E₂,G,W₀,q,short⟩ := actual_selected_short_carrier a v cf.1.1 dt
    s.finite.crit s.finite.supp ax a₀ orig
  refine ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,orig,_,_,_,_,_,_,_,_,short,?_⟩
  intro n nw N₁ N₂ I₀ U ar D' sub z zi zm
  have d : M.sub D' K' := fun g t => (short.tuples _).mpr
    ⟨n,nw,supportMap_iff.mp ((ar.source _ nw _).mp (sub _ t))⟩
  rw [ar.tower.read _ nw _ sub _,short.read₁ _ _ d,and_iff_right zi]
  exact and_iff_right ((ar.output _ nw _).mpr (supportMap_iff.mpr zm))

end Derived
end IU13B1.Neeman
