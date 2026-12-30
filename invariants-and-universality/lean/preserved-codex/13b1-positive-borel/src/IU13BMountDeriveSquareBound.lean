import IU13BMountDeriveFirst
import IU13BNativeRule5QuotientLabels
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

theorem little_square (h : Inaccessible M κ) (mκ : M.mem m κ)
    (sq : M.Product m m I) : ¬M.AtMost κ I := by
  intro bad
  obtain ⟨n,cn,eq,b⟩ := ZFCModel.initial (ord_mem h.1.1 mκ)
  have nk : M.mem n κ := b.elim (fun e => e.symm ▸ mκ) (fun e => h.1.1.1 _ mκ _ e)
  have finish (c) (ck : M.mem c κ) (ic : M.InfiniteCard c) (mc : M.AtMost m c) : False := by
    obtain ⟨J,j⟩ := M.cartesian c c
    exact smaller h.1 ck (ZFCModel.trans bad (ZFCModel.trans
      (product_bound sq j mc mc) (square ic j)))
  rcases h.1.1.2.2 _ _ nk h.2.1 with t|t|t
  · exact finish n nk ⟨cn,.inl t⟩ (small_of_equinum eq)
  · exact finish M.omega h.2.1 ⟨M.omega_card,.inl rfl⟩
      (ZFCModel.trans (small_of_equinum eq) (sub_bound (M.omega_ord.1 _ t)))
  · exact finish n nk ⟨cn,.inr t⟩ (small_of_equinum eq)

theorem room_two (h : Inaccessible M κ) (aκ : M.mem a κ) (bκ : M.mem b κ) :
    ∃ m, M.mem m κ ∧ M.mem a m ∧ M.mem b m := by
  have inf : M.InfiniteCard κ := ⟨h.1,.inr h.2.1⟩
  rcases h.1.1.2.2 _ _ aκ bκ with e|e|e
  · obtain ⟨m,mk,am⟩ := larger inf aκ
    exact ⟨_,mk,am,e ▸ am⟩
  · obtain ⟨m,mk,bm⟩ := larger inf bκ
    exact ⟨_,mk,h.1.1.2.1 _ mk _ bm _ e,bm⟩
  · obtain ⟨m,mk,am⟩ := larger inf aκ
    exact ⟨_,mk,am,h.1.1.2.1 _ mk _ am _ e⟩

end Derived
end IU13B1.Neeman
