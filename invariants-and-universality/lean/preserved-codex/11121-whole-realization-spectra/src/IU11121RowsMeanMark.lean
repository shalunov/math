import IU11121RowsMeanInduction
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F G H I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : IU11121.ProductSpace.N V}

open IU11121.Spectra.Recursive
variable {A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
  {A₂ B₂ C₂ x₂ y₂ v₂ G₂ : W'.obj}


open IU11121.InternalTree
local notation "Iℕ" => IU11121.ProductSpace.N
variable {κ : Measured.Kind} {N Φ P : V.obj}
variable {π τ σ : V.obj}
variable {R : V.obj} {side : Bool}

variable {a₀ b₀ c₀ : V.obj → Iℕ V}

theorem score_mark (fj : FiniteSet V J) (mu : V.Map u J V.omega)
    (cap : ∀ j, V.mem j J → V.sub (V.app u j) β.val) (d : Iℕ V) :
    ∃ G, V.sub G J ∧ (∀ j, V.mem j G → β ≤ amountAt V u j * d) ∧
      unitTotal V J u * d ≤ number V J * β + number V G * (β*d) := by
  obtain ⟨G,read⟩ := V.cut J (push u (push β.val (V.env d.val)))
    (fun z => ∃ x y, V.atPair (z 1) (z 0) x ∧ NatMul V.toSets x (z 3) y ∧ V.sub (z 2) y)
    (by repeat' first | apply codeNatMul | apply D.atPair | apply D.some | apply D.both | apply D.sub)
  have sub : V.sub G J := fun _ m => ((read _).mp m).1
  have rg (j) (mj : V.mem j J) : V.mem j G ↔ β ≤ amountAt V u j*d := by
    rw [read]
    constructor
    · rintro ⟨_,x,y,ux,xy,le⟩
      change NatMul V.toSets x d.val y at xy
      rw [← map_at mu (show V.atPair u j x from ux),← num_recover (mu.2 _ mj).1,mul_iff] at xy
      subst y
      exact ProductSpace.N.sub.mpr le
    intro le
    have h := (mu.2 _ mj).2
    rw [← num_recover (mu.2 _ mj).1] at h
    exact ⟨mj,_,_,h,mul_iff.mpr rfl,ProductSpace.N.sub.mp le⟩
  obtain ⟨c,tc,onG,offG⟩ := tally_exception (fin_sub fj sub) sub (β*d)
  refine ⟨G,sub,fun _ m => (rg _ (sub _ m)).mp m,?_⟩
  apply tally_le (tally_scale (unit_tally fj mu).1 d) (tally_add (tally_const fj β) tc)
  intro j mj
  by_cases h : V.mem j G
  · rw [onG _ h]
    exact (mul_le_mul_of_nonneg_right ((amount_bound mu mj β).mpr (cap _ mj))
      (ProductSpace.N.nonneg _)).trans (le_add_of_nonneg_left (ProductSpace.N.nonneg _))
  rw [offG _ h,add_zero]
  exact le_of_not_ge fun l => h ((rg _ mj).mpr l)

theorem count_marked {j g t a b e w z : Iℕ V}
    (bp : 0 < b) (eq : a*t*(1+1) = 1*b) (orig : 1*t ≤ 2*w) (small : 16*e ≤ b)
    (avg : j*(w*a) ≤ z+j*e) (cap : z*16 ≤ j*b+g*(b*16)) : j ≤ 8*g := by
  have right : b ≤ 4*(w*a) := by
    rw [one_mul] at eq orig
    rw [← eq,mul_comm a t,mul_assoc]
    exact (mul_le_mul_of_nonneg_right orig (ProductSpace.N.nonneg _)).trans_eq (by ring)
  have le : j*b ≤ 4*(z+j*e) := calc
    _ ≤ j*(4*(w*a)) := mul_le_mul_of_nonneg_left right (ProductSpace.N.nonneg _)
    _ = 4*(j*(w*a)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left avg (ProductSpace.N.nonneg _)
  have final : 16*(j*b) ≤ 8*(8*g*b)+8*(j*b) := calc
    _ ≤ 16*(4*(z+j*e)) := mul_le_mul_of_nonneg_left le (ProductSpace.N.nonneg _)
    _ = 4*(z*16)+4*j*(16*e) := by ring
    _ ≤ 4*(j*b+g*(b*16))+4*j*b := add_le_add
      (mul_le_mul_of_nonneg_left cap (ProductSpace.N.nonneg _))
      (mul_le_mul_of_nonneg_left small (ProductSpace.N.nonneg _))
    _ = _ := by ring
  have pos : 0 < (8:Iℕ V) := (two_positive V).trans_le
    ((le_add_of_nonneg_right (a:=2) (ProductSpace.N.nonneg 6)).trans_eq (by ring))
  apply cancel_pos_right _ bp
  apply cancel_pos_left _ pos
  apply le_of_add_le_add_right (a:=8*(j*b))
  exact (le_of_eq (by ring)).trans final

end
end IU11121.Spectra.FreshRows
