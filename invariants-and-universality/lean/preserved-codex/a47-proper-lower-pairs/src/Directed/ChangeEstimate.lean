import Directed.MatchTest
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
variable {E H₀ : N M → Real M → Prop} {v L r : N M}
variable {n₁ n₂ n₃ n₄ : Γ → N M}

/-- A finite comparison estimate for two internally indexed disjoint
families. No distributional lower bound on a cell is needed. The
common index may cover only part of the joint observation. -/
theorem change_estimate (g : ChoiceDef M E) (h : ChoiceDef M H₀)
    (y : ∀ i, Local L (E i)) (z : ∀ i, Local L (H₀ i))
    (u : Disjoint E) (v : Disjoint H₀) (l : m ≤ L) (p : 0 < ω) (e : N M) :
    Thin (fun x => ∃ i, E i x ∧ H₀ i x ∧
      testLevel ω (S e) ≤ variation E H₀ i L ω x m) e := by
  let Q := matched E H₀ L ω m (S e)
  have d : ChoiceDef M Q := matchedD g h L ω m _
  have a (i) : Local L (Q i) := matchedL g h (y i) (z i) l _ _
  have w : nested (gather Q) := by
    rintro i j t x ⟨r,c,b⟩
    exact ⟨r,tll c t,b⟩
  have o (n) : Overt (gather Q n) := fun x b =>
    ⟨L,fun _ t => gather_local a _ _ _ t b⟩
  have r (n) : Thin (gather Q n) e := by
    apply clopen_thin (fun x => gatherD d (Num.const n) x) (gather_local a n)
    have c := ll (matched_gather g h y z u v l p (S e) n)
      (sum_mono (size_le (fun x => gatherD g (Num.const _) x) _)
        (size_le (fun x => gatherD h (Num.const _) x) _))
    rw [stretch_s] at c
    exact cancel_stretch (n:=1) (by rw [double_stretch,double_stretch];exact c)
  apply (union_price (gatherD d) w o r).sub
  rintro x ⟨i,b,c,r⟩
  exact ⟨S i,i,next _,⟨b,c⟩,r⟩

def restricted (E : N M → Real M → Prop) (D : Real M → Prop) (i : N M) (x : Real M) :=
  E i x ∧ D x

theorem restrictedD (g : ChoiceDef M E) (d : Region M D) : ChoiceDef M (restricted E D) :=
  fun i x => (g i x).and (d x)

theorem restrictedL (y : ∀ i, Local L (E i)) (a : Local L D) (i : N M) :
    Local L (restricted E D i) := fun x z l t => ⟨y i x z l t.1,a x z l t.2⟩

theorem restricted_disjoint (u : Disjoint E) (D : Real M → Prop) :
    Disjoint (restricted E D) := fun _ _ _ b c => u _ _ _ b.1 c.1

theorem restriction_estimate (g : ChoiceDef M E) (d : Region M D)
    (y : ∀ i, Local L (E i)) (z : Local L D) (u : Disjoint E)
    (l : m ≤ L) (p : 0 < ω) (e : N M) :
    Thin (fun x => D x ∧ ∃ i, E i x ∧
      testLevel ω (S e) ≤ variation E (restricted E D) i L ω x m) e :=
  (change_estimate g (restrictedD g d) y (restrictedL y z) u
    (restricted_disjoint u _) l p e).sub
    (by rintro x ⟨a,i,b,t⟩;exact ⟨i,b,⟨b,a⟩,t⟩)

end Predictor

end Directed
