import IU11121RowsChainAlignment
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

theorem names_aligned (P : Presentation O) (g₀ : Generic O G₀)
    (x y C : V.obj) (mf : V.Map f V.omega A) (le : α ≤ β)
    (start : Aligned (extension P g₀) κ (g₀.name x) (g₀.name y) (g₀.name C)
      (g₀.name (V.app f α.val)) (g₀.name (V.app f α.val))
      (check P g₀ α.val) (check P g₀ α.val))
    (steps : ∀ a : Iℕ V, a < β →
      Aligned (extension P g₀) κ (g₀.name x) (g₀.name y) (g₀.name C)
      (g₀.name (V.app f a.val)) (g₀.name (V.app f (a+1).val))
      (check P g₀ a.val) (check P g₀ (a+1).val)) :
    Aligned (extension P g₀) κ (g₀.name x) (g₀.name y) (g₀.name C)
      (g₀.name (V.app f α.val)) (g₀.name (V.app f β.val))
      (check P g₀ α.val) (check P g₀ β.val) := by
  let W := extension P g₀
  have bc := ground_change P g₀
  let c (n : Iℕ V) : Iℕ W := ⟨check P g₀ n.val,(bc.nat _).mpr n.num⟩
  obtain ⟨v,r,mv,ev⟩ := evaluate_sequence P g₀ mf
  rw [bc.omega] at mv
  rw [← ev _ α.num,← ev _ β.num]
  have cle : c α ≤ c β := ProductSpace.N.sub.mpr ((bc.sub _ _).mpr (ProductSpace.N.sub.mp le))
  refine chain_alignment (normalized P g₀) mv cle ?_ ?_
  · rw [← ev _ α.num] at start
    exact start
  intro a la
  obtain ⟨n,mn,ea⟩ := bc.naturals a.num
  let b : Iℕ V := ⟨n,mn⟩
  have eq : a = c b := Subtype.ext ea.symm
  rw [eq] at la ⊢
  have lt : b < β := ProductSpace.N.lt.mpr ((bc.mem _ _).mp (ProductSpace.N.lt.mp la))
  have suc : c b + 1 = c (b+1) := by
    apply Subtype.ext
    refine (next_val (c b)).trans ?_
    change W.succ (check P g₀ b.val) = check P g₀ (b+1).val
    rw [next_val,bc.succ]
  have h := steps b lt
  rw [← ev _ b.num,← ev _ (b+1).num] at h
  rw [suc]
  exact h

end
end IU11121.Spectra.FreshRows
