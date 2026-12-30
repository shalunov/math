import IU13BMountBankSuccessor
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


namespace Bank
open Calculus
variable {C' D' I' K' B' W₀ h' f' g' a' b' x' y' z' Z' Y₀ : M.obj}
variable {m : Nat} {p₁ p₂ q₁ q₂ : Pred M}
variable {b₀ : Book M X Y m U V K}

theorem first_restriction (r₀ : RegularCut M N α U A) (w : M.mem M.omega α)
    (sn : M.mem (M.succ α) N) (e : Elementary M N P j) (p : Stocked M P) :
    ∃ s, Prepared M N α A (M.app j A) s ∧ ∀ k, M.mem k A → M.app s k = M.app j k := by
  obtain ⟨r,w'⟩ := regular_image r₀ w e p.trans sn
  obtain ⟨_,_,_,_,s,es,fit⟩ := shifted_restriction r₀.hist r₀.top sn e p.trans
  have stock : Stocked M (M.app j A) :=
    ⟨⟨r.relative_local p.toLocal w',source_below r p.toFragment w' p.countable⟩,
      r.hist.bounds r.top r.lim,r.lists w' p.toFragment p.lists⟩
  refine ⟨s,⟨stock,es,?_⟩,fit⟩
  intro k ka small
  have kn := r₀.hist.trans _ r₀.inner _ ka
  rw [fit _ ka]
  exact Los.selects_at_cut r p.toLocal w' ((e.mem_iff kn r₀.inner).mpr ka)
    (no_cofinal_image r₀.hist.trans p.trans e kn r₀.hist.height small)

end Bank
end IU13B1.Neeman
