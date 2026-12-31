import Directed.FrequencyPair
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted Inverse
noncomputable section
namespace Directed
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w : N M} {a b c f o : Fn M}
variable {B C X Y Z R P Q T U V W G : Real M}
variable {x y z : Γ → Real M} {p q : Γ → N M}
variable {J : Real M → M.obj} {H : M.obj}
open Classical Computes
set_option maxHeartbeats 550000
set_option maxRecDepth 2000


namespace Predictor
open RR.Internal.Consumer RR.Internal.Reading Labels MaskRead
variable {D : Real M → Prop} {F : Real M → Real M}
variable {b₀ : N M}
set_option maxHeartbeats 1400000
open scoped FirstJump.Transfer.Internal MartinLR.Grid
open MartinLR.Grid
open FirstJump.Transfer.Internal (plus_eq)
variable {a₁ a₂ b₁ b₂ x₁ x₂ α β γ δ ε ρ ξ θ ζ η ω χ ν μ κ : N M}
set_option maxHeartbeats 2500000
set_option maxRecDepth 4800
variable {D₀ E R₀ S₀ : Real M → Prop} {L r : N M}
variable {R : N M → N M → Real M → Prop} {P₀ : N M → Prop} {Q₀ : N M → N M → Prop}
variable {G₀ : Real M → Real M} {g₀ : Fn M} {U₀ : N M → N M → Real M → Prop}

def closeCounts (p q r s t : N M) := t * diff (p*s) (r*q) ≤ q*s

theorem band_cross (h : α*κ ≤ β*χ+κ) (k : β*ξ ≤ α*ζ+ζ) :
    β*(ξ*κ) ≤ β*(χ*ζ) + 2*(κ*ζ) := by
  have p := sum_mono (mul_rle h ζ) (mul_rle k κ)
  simp only [plus_eq] at p
  apply pad _ _ _ p
  grind

theorem band_dist (a : Band D E α β m) (b : Band R₀ E α β n) :
    β * diff (size (meet D E) m * size R₀ n) (size (meet R₀ E) n * size D m)
      ≤ 2*(size D m * size R₀ n) := by
  rcases diff_spec (size (meet D E) m * size R₀ n) (size (meet R₀ E) n * size D m) with e|e
  · have q := band_cross b.1 a.2
    apply pad _ _ _ q
    grind
  have q := band_cross a.1 b.2
  apply pad _ _ _ q
  grind

theorem band_close (a : Band D E α (2*β) m) (b : Band R₀ E α (2*β) n) :
    closeCounts (size (meet D E) m) (size D m) (size (meet R₀ E) n) (size R₀ n) β := by
  unfold closeCounts
  apply dropL (show 0 < (2:N M) from ltS.mpr (zle _))
  have t := band_dist a b
  apply ll _ t
  exact Or.inl (by grind)

def PairwiseClose (f : Fn M) (R : N M → N M → Real M → Prop) (X : Real M)
    (g : Fn M) (U₀ : N M → N M → Real M → Prop) (Y : Real M) (E : Real M → Prop)
    (β : N M) :=
  ∃ n, ∀ j l, n ≤ j → n ≤ l →
    closeCounts (size (meet (R j (Cyl X j)) E) (f j)) (size (R j (Cyl X j)) (f j))
      (size (meet (U₀ l (Cyl Y l)) E) (g l)) (size (U₀ l (Cyl Y l)) (g l)) β

/-- The two finite tables can be refined independently after one
common internal stage. The bound is on the cross products, so zero
masses are harmless. -/
theorem posterior_cauchy (ad : AD M) (a : MapD F) (b : MapD G₀)
    (d : Region M D) (h : RowsAt F D f R) (g : RowsAt G₀ D g₀ U₀)
    (v : ∀ x y, D x → D y → (F x = F y ↔ G₀ x = G₀ y))
    (u : Region M E) (r : ∀ j, Local (f j) E) (w : ∀ j, Local (g₀ j) E) (β : N M) :
    AE (fun x => D x → PairwiseClose f R (F x) g₀ U₀ (G₀ x) E β) := by
  apply (frequency_pair ad a b d h g v u r w (2*β)).mono
  intro x t y
  obtain ⟨_,n,_,z⟩ := t y
  exact ⟨n,fun j l c p => band_close (z j c).1 (z l p).2⟩

end Predictor

end Directed
