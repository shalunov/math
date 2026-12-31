import Directed.AffinityRoot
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

def matched (E H₀ : N M → Real M → Prop) (L ω m e i : N M) (x : Real M) :=
  (E i x ∧ H₀ i x) ∧ testLevel ω e ≤ variation E H₀ i L ω x m

theorem matchedD (g : ChoiceDef M E) (h : ChoiceDef M H₀) (L ω m e : N M) :
    ChoiceDef M (matched E H₀ L ω m e) := fun i x =>
  ((g i x).and (h i x)).and ((Num.const _).le (variationD g h i (Num.const _)
    (Num.const _) x (Num.const _)))

theorem matchedL (g : ChoiceDef M E) (h : ChoiceDef M H₀) (y : Local L (E i))
    (z : Local L (H₀ i)) (l : m ≤ L) (ω e : N M) :
    Local L (matched E H₀ L ω m e i) := by
  rintro X Y t ⟨⟨a,b⟩,p⟩
  refine ⟨⟨y _ _ t a,z _ _ t b⟩,?_⟩
  rwa [←variation_move g h _ _ _ (t.mono l)]

theorem matched_price (g : ChoiceDef M E) (h : ChoiceDef M H₀) (y : Local L (E i))
    (z : Local L (H₀ i)) (l : m ≤ L) (p : 0 < ω) (e : N M) :
    stretch (size (matched E H₀ L ω m e i) L) e ≤ plus (size (E i) L) (size (H₀ i) L) := by
  have b := test_price (chooseR (matchedD g h L ω m e) i) g h
    (fun _ t => t.1) (matchedL g h y z l _ _) y z l p (fun _ t => t.2)
  apply undo_sqr
  apply ll b
  rw [plus_eq]
  exact slack (size (E i) L * size (E i) L + size (H₀ i) L * size (H₀ i) L +
    size (E i) L * size (H₀ i) L) (by grind)

theorem matched_gather (g : ChoiceDef M E) (h : ChoiceDef M H₀) (y : ∀ i, Local L (E i))
    (z : ∀ i, Local L (H₀ i)) (u : Disjoint E) (v : Disjoint H₀)
    (l : m ≤ L) (p : 0 < ω) (e n : N M) :
    stretch (size (gather (matched E H₀ L ω m e) n) L) e ≤
      plus (size (gather E n) L) (size (gather H₀ n) L) := by
  let Q := matched E H₀ L ω m e
  have d : ChoiceDef M Q := matchedD g h L ω m e
  have a (i) : Local L (Q i) := matchedL g h (y i) (z i) l _ _
  have r : Disjoint Q := fun _ _ _ b c => u _ _ _ b.1.1 c.1.1
  apply IU823FO.D.ind (r:=fun n => stretch (size (gather Q n) L) e ≤
    plus (size (gather E n) L) (size (gather H₀ n) L)) _ _ _ n
  · let j := Num.norm (V.root M)
    have t {S : N M → Real M → Prop} (q : ChoiceDef M S) :
        Num (base M) (fun b => size (gather S (asN M b)) L) :=
      measureD (P:=fun b => gather S (asN M b)) (Num.const L)
        (gatherD q j.up.up (RV.view (V.last _)))
    exact (stretchD (t d) (Num.const _)).le ((t g).add (t h))
  · rw [gather_zero,gather_zero,gather_zero,zero_stretch];exact zle _
  intro j ih
  rw [gather_step d a r,gather_step g y u,gather_step h z v,stretch_add]
  apply ll (sum_mono ih (matched_price g h (y j) (z j) l p e))
  apply Or.inl
  simp only [plus_eq]
  grind

end Predictor

end Directed
