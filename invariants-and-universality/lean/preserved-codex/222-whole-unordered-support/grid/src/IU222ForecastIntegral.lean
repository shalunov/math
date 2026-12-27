import IU222FreeTail
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


namespace Stopping
set_option maxHeartbeats 6500000
variable {P Q U : Real M → Prop} {X Y : Real M → Real M} {J F H : Real M → N M}
    {T : N M → Real M → Prop} {B R : N M → Real M → N M}
    {a b c d i j k m n o l q z : N M} {r s : Real M}


open Directions
variable {G : M.obj} {x C E u v : Real M} {f g : Fn M}
    {J₀ L T₀ U₀ V₀ : N M → Real M → N M} {W : Stream M} {h : N M}

open IU863.Labels.Walsh Lean.Grind.OrderedRing
open Switch (nweight)
set_option maxHeartbeats 9000000
variable {W₀ : N M → N M → Real M → N M}

open Likelihood

theorem linear_integral (ad : AD M) (p : Region M P) (x : SignalD M X) (y : SignalD M Y)
    (w : Chart d g) (q : Region M Q) (h : AtDepth P X Y (baseAt o d j) Q)
    (e : ∀ s, Q s → ∀ i, i < pow d → page P X Y o d g z j i s = page P X Y o d g z j i r)
    (u : IndexD M F) (l : ∀ s, F s ≤ b) (v : ∀ s, Q s → F s = weighted c (actual P X Y o d z j s)) :
    Under (timesCost z (layers F b Q))
      (timesCost (weighted c (tally (normSq (page P X Y o d g z j)) (pow d) r)) (units Q)) := by
  let J := page P X Y o d g z j
  let R := words Q X o d j g
  let L := fun i => timesCost z (layers F b (R i))
  let H := fun i => timesCost c (timesCost (tally (normSq J) i r) (units Q))
  have f := layers_ad ad u b
  have a : Indices M (normSq J) := normSqD (pageD p x y o w z j)
  have t : Tabulated M L := words_table (multiply_ad f z) q x o j w
  have k : Tabulated M H := fun i m => weightedD (Num.const c) (tally_units ad q a r i m)
  suffices s : Under (L (pow d)) (H (pow d)) by
    unfold L R at s
    rw [words_all _ _ _ _ w] at s
    exact s.trans (exact_under fun k => by unfold H timesCost; rw [wt_assoc]; exact refl _)
  apply prefix_compare t k
  · exact exact_under fun k => by
      rw [show L 0 k = 0 from words_zero (multiply_ad f z) Q X o d j g k]
      exact zle _
  intro i l₀ ih
  let D₀ := fun t => Q t ∧ digitTest X (digitQuery o d j (g i)) t
  have D₁ : Region M D₀ := fun r => (q r).and (digitTests x (Num.const _) r)
  have g₀ := words_step (multiply_ad f z) q x o j w l₀
  have a₀ : Under (timesCost z (layers F b D₀))
      (timesCost c (timesCost (normSq J i r) (units Q))) := by
    by_cases m : ∃ t, D₀ t
    · have s (t) (l : D₀ t) : F t = weighted c (J i r) := by
        have j₀ := l.2
        simp only [digitTest,digitQuery,lo_cp,hi_cp,Digit] at j₀
        rw [v t l.1,actual,j₀,← show page P X Y o d g z j i t = J i r from e t l.1 i l₀]
        rfl
      obtain ⟨t,r₀⟩ := m
      have m := ll (.inl (s t r₀).symm) (l t)
      have h₀ := (rank_upper ad p x y (digitTests x) q h (i:=digitQuery o d j (g i)) (a:=J i r)
        (b:=z) (fun t b => e t b i l₀)).scale (weighted c (J i r))
      refine (exact_under ?_).trans (h₀.trans (exact_under ?_))
      · intro k
        unfold timesCost
        rw [layers_constant u D₁ m s,← wt_assoc,wt_comm z,wt_assoc]
        exact refl _
      intro k
      unfold timesCost normSq Decode.square
      rw [wt_assoc,wt_assoc]; exact refl _
    have n : D₀ = fun _ => False := funext fun t => propext (iff_of_false (fun u => m ⟨_,u⟩) id)
    rw [n]
    exact exact_under fun k => by rw [timesCost,f.empty,weighted_zero]; exact zle _
  refine g₀.1.trans ((ih.add a₀).trans (exact_under ?_))
  intro k
  unfold addCost H timesCost
  rw [tally_s a,wt_left_add,wt_add]; exact refl _

end Stopping
end IU222FO.Decode
