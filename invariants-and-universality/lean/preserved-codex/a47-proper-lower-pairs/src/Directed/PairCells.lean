import Directed.TrialEstimates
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

namespace Tensor
open Predictor Product.PrimeRow
open scoped FirstJump.Transfer.Internal MartinLR.Grid
open MartinLR.Grid
open FirstJump.Transfer.Internal (plus_eq)
variable {a₁ a₂ b₁ b₂ x₁ x₂ α β γ δ ε ρ ξ θ ζ η ω χ ν μ κ : N M}
set_option maxHeartbeats 770000
set_option maxRecDepth 4800
variable {r s₁ s₂ h₁ h₂ l₁ l₂ z₁ z₂ W₁ : N M}
open FirstJump.Internal.Estimates (Matrix singleton_sum)
open PrefixGap
variable {P₁ P₂ : Track M}

open Energy
variable {C₀ : Coins m}
open RR.Internal.Reading
variable {D₀ : Real M → Prop} {Φ : Real M → Real M} {τ : N M → Real M → N M}

theorem reassemble (X : Real M) : join (fstTape X) (sndTape X) = X := by
  let i := Num.norm (V.root M)
  have u : Inside (fun i => bit X (ev i)) :=
    graph_exists (bitD (RV.const _) (i.add i))
  have v : Inside (fun i => bit X (S (ev i))) :=
    graph_exists (bitD (RV.const _) (i.add i).s)
  apply Real.by_bit
  intro j
  rcases parity j with ⟨k,e|e⟩
  · rw [e]
    exact (join_spec _ _ k).1.trans ((u.bit_tape k).trans (bit_bool _ _))
  rw [e]
  exact (join_spec _ _ k).2.trans ((v.bit_tape k).trans (bit_bool _ _))

theorem parts (u : Agree X Y (ev n)) : Agree (fstTape X) (fstTape Y) n ∧
    Agree (sndTape X) (sndTape Y) n :=
  agree_parts (by simpa only [reassemble] using u)

def address (C : Coins m) (a : N M) :=
  cp (Lottery.Grid.digit C (fstTape (sample a))) (Lottery.Grid.digit C (sndTape (sample a)))

theorem address_in (C : Coins m) : Inside (address C) :=
  let x := sampleD (Num.norm (V.root M))
  graph_exists ((Lottery.Grid.digitD C (fstD x)).cp (Lottery.Grid.digitD C (sndD x)))

def decode (C : Coins m) (a : N M) := join (point C (lo a)) (point C (hi a))

theorem decoded (C : Coins m) (X : Real M) :
    Agree X (decode C (address C (Cyl X (ev C.width)))) (ev C.width) := by
  unfold address decode
  rw [lo_cp,hi_cp]
  have h := agreeCyl (a:=X) (sample_mem (Cyl X (ev C.width)))
  have t := join_agree (point_eq C (fstTape (sample (Cyl X (ev C.width)))))
    (point_eq C (sndTape (sample (Cyl X (ev C.width)))))
  rw [reassemble] at t
  exact fun i l => (h i l).trans (t i l).symm

theorem area_bound (C : Coins m) (a : Region M D₀) (v : Local (ev C.width) D₀) :
    size D₀ (ev C.width) ≤ area m m (fun i j => D₀ (join (point C i) (point C j))) := by
  have q : SeqDef M (fun i j => D₀ (join (point C i) (point C j))) :=
    fun i j => a ((pointD C i).join (pointD C j))
  apply (size_card a _).le (area_card q _ _) (address_in C)
  · rintro _ ⟨x,rfl,h⟩
    have z := v _ _ (decoded C x) h
    simp only [decode,address,lo_cp,hi_cp] at z
    exact ⟨_,_,(Lottery.Grid.digit_get C _).1,⟨z,(Lottery.Grid.digit_get C _).1⟩,rfl⟩
  rintro _ _ ⟨x,rfl,_⟩ ⟨y,rfl,_⟩ h
  have p := decoded C x
  rw [h] at p
  exact (cyl_eq p).trans (cyl_eq (decoded C y)).symm

end Tensor

end Directed
