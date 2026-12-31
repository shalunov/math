import Directed.CodedPieces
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

def meet (D E : Real M → Prop) (x : Real M) := D x ∧ E x

theorem meetR (d : Region M D) (u : Region M E) : Region M (meet D E) :=
  fun x => (d x).and (u x)

theorem meetL (d : Local n D) (u : Local n E) : Local n (meet D E) :=
  fun _ _ l t => ⟨d _ _ l t.1,u _ _ l t.2⟩

theorem meet_error (a : approx D E b₀) (D₀ : Real M → Prop) :
    approx (meet D D₀) (meet E D₀) b₀ :=
  Thin.sub a (fun _ t e => t (and_congr_left' e))

theorem count_error (d : Region M D) (u : Region M E) (x : Local L D) (y : Local L E)
    (a : approx D E b₀) : pow b₀ * size D L ≤ pow b₀ * size E L + pow L := by
  let Z := fun t => ¬(D t ↔ E t)
  have r : Region M Z := fun t => ((d t).iff (u t)).neg
  have l : Local L Z := by
    intro s t h v p
    have w : Agree t s L := fun _ k => (h _ k).symm
    exact v ⟨fun q => y _ _ w (p.mp (x _ _ h q)),fun q => x _ _ w (p.mpr (y _ _ h q))⟩
  have w : size D L ≤ plus (size E L) (size Z L) := by
    apply union_count (size_card d _) (size_card u _) (size_card r _) (slice_local u _) (slice_local r _)
    rintro _ ⟨t,rfl,z⟩
    by_cases f : E t
    · exact .inl ⟨t,rfl,f⟩
    exact .inr ⟨t,rfl,fun q => f (q.mp z)⟩
  rw [←MartinLR.Grid.mul_eq,←MartinLR.Grid.mul_eq,power_left,power_left]
  have o := stretch_mono b₀ w
  rw [stretch_add] at o
  exact ll o (monoR _ (clopen_price r l a))

def Paid (E R₀ : Real M → Prop) (α β L : N M) :=
  α*size E L ≤ β*size (meet E R₀) L

theorem paid_later (d : Region M D) (u : Region M E) (x : Local L D) (y : Local L E)
    (t : L ≤ m) (s : Paid D E α β L) : Paid D E α β m := by
  obtain ⟨j,rfl⟩ := apart t
  unfold Paid at *
  rw [size_scale d x,size_scale (meetR d u) (meetL x y),
    ←power_left,←power_left,MartinLR.Grid.mul_eq,MartinLR.Grid.mul_eq]
  apply ll _ (ll (mul_lle (pow j) s) _)
  · exact Or.inl (by grind)
  exact Or.inl (by grind)

theorem paid_error (d : Region M D) (u : Region M E) (r : Region M R₀)
    (x : Local L D) (y : Local L E) (w : Local L R₀)
    (a : approx D E b₀) (s : Paid E R₀ α β L) :
    pow b₀ * (α*size D L) ≤ pow b₀ * (β*size (meet D R₀) L) + (α+β)*pow L := by
  have p := mul_lle α (count_error d u x y a)
  have q := mul_lle β (count_error (meetR u r) (meetR d r) (meetL y w) (meetL x w)
    (meet_error a.symm R₀))
  have t := mul_lle (pow b₀) s
  have o := sum_mono p (sum_mono q t)
  simp only [plus_eq] at o
  apply pad _ _ _ o
  grind

end Predictor

end Directed
