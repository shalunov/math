import IU11121RowsMovesByAge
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


open IU16410.CohenRealization
variable {O : Forcing.Order V.toSets} {M₀ : Presentation O} {G₀ : Set V.obj}
variable {ι : V.obj → W.obj}

open IU11121.InternalTree
variable {D₀ : MeasuredIteration V Z J} {H₁ T₁ E₁ : W.obj}

variable {φ ψ : Formula} {σ : ℕ → V.obj}

local notation "Iℕ" => IU11121.ProductSpace.N
variable {κ : Measured.Kind} {Φ N car : V.obj} {book : ScaleBook D₀}

variable {R : V.obj} {st : Forcing.Stage V.toSets}

variable {X₀ S₀ B₀ F₀ p₀ h₀ a₀ p₁ S₁ B₁ F₁ h₁ a₁ : V.obj}

theorem alignedD (std : StandardApp V) (κ : Measured.Kind) (a b c x y i j : ℕ) :
    V.D (fun z => Aligned V κ (z a) (z b) (z c) (z x) (z y) (z i) (z j)) := by
  obtain ⟨φ,hφ⟩ := UniversalCode.alignedC κ a b c x y i j
  exact ⟨φ,hφ V std⟩

theorem chain_alignment (std : StandardApp V) (my : V.Map y V.omega A)
    (le : α ≤ β)
    (start : Aligned V κ Φ N car (V.app y α.val) (V.app y α.val) α.val α.val)
    (step : ∀ a : Iℕ V, a < β → Aligned V κ Φ N car
      (V.app y a.val) (V.app y (a+1).val) a.val (a+1).val) :
    Aligned V κ Φ N car (V.app y α.val) (V.app y β.val) α.val β.val := by
  obtain ⟨B,rd⟩ := V.cut V.omega
    (push α.val (push β.val (push y (push Φ (push N (push car (V.env (V.app y α.val))))))))
    (fun z => V.sub (z 1) (z 0) ∧ V.sub (z 0) (z 2) ∧
      ∃ p, V.atPair (z 3) (z 0) p ∧ ¬Aligned V κ (z 4) (z 5) (z 6) (z 7) p (z 1) (z 0))
    (by repeat' first | apply alignedD std | apply D.atPair | apply D.sub | apply D.neg |
          apply D.some | apply D.both)
  by_contra no
  have bad := (rd _).mpr ⟨β.num,ProductSpace.N.sub.mp le,ProductSpace.N.sub.mp
    (le_refl β),_,(my.2 _ β.num).2,no⟩
  obtain ⟨n,mn,least⟩ := V.laws.foundation B (nonempty_set bad)
  obtain ⟨nn,lo,hi,p,yp,fail⟩ := (rd _).mp mn
  obtain rfl := map_at my yp
  let a : Iℕ V := ⟨n,nn⟩
  have low : α ≤ a := ProductSpace.N.sub.mpr lo
  have high : a ≤ β := ProductSpace.N.sub.mpr hi
  apply fail
  change Aligned V κ Φ N car (V.app y α.val) (V.app y a.val) α.val a.val
  rcases eq_or_lt_of_le low with e|lt
  · rwa [← e]
  obtain ⟨b,eb⟩ := internal_gap (ge_one (lt_of_le_of_lt (ProductSpace.N.nonneg α) lt))
  rw [add_comm] at eb
  have l : b < a := eb.symm ▸ lt_add_of_pos_right _ ProductSpace.N.one_pos
  have lo' : α ≤ b := by
    rw [eb] at lt
    exact le_of_add_le_add_right (step_le.mpr lt)
  have ih : Aligned V κ Φ N car (V.app y α.val) (V.app y b.val) α.val b.val := by
    by_contra no'
    exact least _ (ProductSpace.N.lt.mp l) ((rd _).mpr ⟨b.num,ProductSpace.N.sub.mp lo',
      ProductSpace.N.sub.mp (le_trans l.le high),_,(my.2 _ b.num).2,no'⟩)
  rw [eb]
  exact Aligned.trans (α:=α) (β:=b) (γ:=b+1) ih (step b (lt_of_lt_of_le l high)) lo'

end
end IU11121.Spectra.FreshRows
