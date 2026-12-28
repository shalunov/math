import IU11121RowsSuccessorFilter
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

variable {P : Presentation O} {τ : V.obj}

variable {L₀ L₁ Y₀ Y₁ : V.obj}

variable {mi : V.mem i J} {Q₀ : Presentation (D₀.stages i).forcing}

variable {R₀ : ∀ M : ZFCModel.{0}, M.obj → M.obj → M.obj → M.obj → Prop}

variable {R₁ : ∀ M : ZFCModel.{0}, M.obj → M.obj → M.obj → M.obj → M.obj → Prop}

variable {G' : Set V.obj} {U₃ X₃ Y₃ F₃ : W.obj}

variable {gen : Generic D₀.order G₀}

variable {mk : V.mem k J}

open IU11121 (Ratio PosRat RatLT Inc FiniteSubset Cylinder Generated Diff UnionSeq)

theorem filter_image (P : Presentation O) (g : Generic O G₀)
    {j : (extension P g).obj → W.obj}
    (hc : BaseChange (extension P g) W j)
    (gr : ∀ x, j (check P g x) = ι x) :
    ContainsFilter V W ι G₀ (j (filterObj P g)) := by
  intro w
  refine (hc.members _ _).trans ?_
  constructor
  · rintro ⟨z,mz,rfl⟩
    obtain ⟨p,mp,rfl⟩ := (filter_mem P g _).mp mz
    exact ⟨p,mp,(gr _).symm⟩
  rintro ⟨p,mp,rfl⟩
  exact ⟨_,(filter_mem P g _).mpr ⟨p,mp,rfl⟩,gr _⟩

theorem lift_unique (P : Presentation O) (g : Generic O G₀)
    {a b : (extension P g).obj → W.obj}
    (ba : BaseChange (extension P g) W a)
    (bb : BaseChange (extension P g) W b)
    (e : ∀ x, a (check P g x) = b (check P g x)) :
    ∀ x, a x = b x := by
  have eq := (filter_image P g (ι := fun x => b (check P g x)) ba e).unique
    (filter_image P g bb (fun _ => rfl))
  intro x
  obtain ⟨y,rfl⟩ := as_name g x
  have a₁ := (valued_name P g y).lift ba
  rw [eq,e] at a₁
  exact a₁.unique ((valued_name P g y).lift bb)

theorem formula_onto (bc : BaseChange V W ι) (onto : Function.Surjective ι)
    (φ : Formula) (s : ℕ → V.obj) : φ.holds W.mem (ι ∘ s) ↔ φ.holds V.mem s := by
  induction φ generalizing s with
  | eq _ _ => exact bc.inject.eq_iff
  | mem _ _ => exact bc.mem _ _
  | bot => exact Iff.rfl
  | imp _ _ a b => exact imp_congr (a _) (b _)
  | all φ h =>
    have a (x) : φ.holds W.mem (push (ι x) (ι ∘ s)) ↔ φ.holds V.mem (push x s) := by
      have eq : push (ι x) (ι ∘ s) = ι ∘ push x s := by funext j;cases j <;> rfl
      rw [eq];exact h _
    exact ⟨fun k x => (a x).mp (k _),fun k y => by
      obtain ⟨x,rfl⟩ := onto y
      exact (a x).mpr (k x)⟩

end
end IU11121.Spectra.FreshRows
