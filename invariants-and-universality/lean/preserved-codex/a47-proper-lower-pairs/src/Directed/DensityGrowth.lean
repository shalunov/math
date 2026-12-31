import Directed.DensityLevel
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
variable {T : N M → Real M → Real M}

def moderate (f : Fn M) (i l m j : N M) (x : Real M) :=
  limited f j i (viewAt f j i x) x m l

theorem moderateD (h : Inside f) (i l m : N M) : ChoiceDef M (moderate f i l m) :=
  fun j x => limitedD h j (Num.const _) (viewD h j (Num.const _) x) x (Num.const _) (Num.const _)

/-- For any fixed likelihood bound and error tolerance, a single source
depth suffices for all sufficiently fine partitions. No subsequence or
pointwise convergence of conditional probabilities is required. -/
theorem density_growth (ad : AD M) (g : FamilyD M T) (h : Inside f) (a : Fits f k T)
    (v : i < k) (e : ∀ Y, AE (fun x => T i x ≠ Y)) (l b₀ : N M) :
    ∃ m r, m ≤ r ∧ ∀ j, r ≤ j → Thin (moderate f i l m j) b₀ := by
  obtain ⟨n,s,z⟩ := small_tiles ad (F:=T i) (fun x => g (Num.const i) x) e
    (S (plus (S (S b₀)) l)) (plus (S (S b₀)) l)
  refine ⟨lo (f n),plus (lo (f n)) n,leP _ _,fun j r => ?_⟩
  have y := ll (leQ _ _) r
  have c := ll (leP _ _) r
  have p := controlled_small ad g h a v y c (ll s y) z
  have w := ll (leP _ _) s
  have t := ll (le_of_lt (next _)) w
  apply (p.either ((cheaper (a n) (monoS t)).either (cheaper (a j) (monoS (ll t y))))).sub
  intro x u
  apply or_iff_not_imp_right.mpr
  intro d
  exact ⟨(not_not.mp (fun q => d (.inl q))) i v,(not_not.mp (fun q => d (.inr q))) i v,u⟩

end Predictor

end Directed
