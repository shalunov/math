import IU13BMountBankAtNext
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

structure Prepared (M : ZFCModel.{0}) (N α A X s : M.obj) : Prop where
  stock : Stocked M X
  arrow : Elementary M A X s
  choose : ∀ κ, M.mem κ A → NoCofinalMap M N κ α → Los.Selects M X (M.app s κ)

theorem first (r₀ : RegularCut M N α U A) (w : M.mem M.omega α)
    (sn : M.mem (M.succ α) N) (e : Elementary M N P j) (p : Local M P)
    (cf : M.Cofinality (M.app j α) (M.app j α))
    (h : levels M (M.app j α) H) (eq : M.app H (M.app j α) = M.app j A)
    (es : Elementary M A (M.app j A) s) (fit : ∀ k, M.mem k A → M.app s k = M.app j k) :
    Prepared M N α A (M.app j A) s := by
  obtain ⟨r,w'⟩ := regular_image r₀ w e p.trans sn
  have stock := initial_stock cf w' h
  rw [eq] at stock
  refine ⟨stock,es,?_⟩
  intro k ka small
  have kn := r₀.hist.trans _ r₀.inner _ ka
  rw [fit _ ka]
  exact Los.selects_at_cut r p w' ((e.mem_iff kn r₀.inner).mpr ka)
    (no_cofinal_image r₀.hist.trans p.trans e kn r₀.hist.height small)

theorem later (r₀ : RegularCut M N α U A) (w : M.mem M.omega α)
    (sn : M.mem (M.succ α) N) (el : Elementary M N P j) (p : Local M P)
    (nt : Next M (M.app j A) B β F H X f A s e D ρ σ)
    (fixed : ∀ k, M.mem k A → M.app F k = M.app j k) :
    Prepared M N α A X s :=
  ⟨nt.stocked,nt.arrow,fun _ ka => next_selects r₀ w sn el p nt ka (fixed _ ka)⟩

end Bank
end IU13B1.Neeman
