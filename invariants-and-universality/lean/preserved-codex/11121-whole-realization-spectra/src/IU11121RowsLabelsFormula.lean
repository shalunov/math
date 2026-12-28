import IU11121RowsGroundLabels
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

def LabelsFormula (κ : Measured.Kind) (φ : Formula) :=
  ∀ M : ZFCModel.{0}, StandardApp M → ∀ s, φ.holds M.mem s ↔
    LevelLabels M κ (s 0) (s 1) (s 2) (s 3) (s 4) (s 5) (s 6)

def InterpretedLabels (V : ZFCModel.{0}) (φ : Formula) (E v x y q T a b c : V.obj) :=
  Interpret V E (push x (push y (push q (push T (push a (push b (V.env c))))))) (stableSentence φ) v

def LabelsCode (V : ZFCModel.{0}) (φ : Formula) (C E v x y q T k X F : V.obj) :=
  ∃ a b c, Checked V C k a ∧ Checked V C X b ∧ Checked V C F c ∧
    InterpretedLabels V φ E v x y q T a b c

theorem interpretedLabelsD (V : ZFCModel.{0}) (φ : Formula) (E v x y q T a b c : Nat) :
    V.D (fun z => InterpretedLabels V φ (z E) (z v) (z x) (z y) (z q) (z T) (z a) (z b) (z c)) := by
  let idx := push x (push y (push q (push T (push a (push b (fun _ => c))))))
  refine (dInterpret V (stableSentence φ) E v idx).congr ?_
  intro z
  have eq : (fun j => z (idx j)) =
      push (z x) (push (z y) (push (z q) (push (z T) (push (z a) (push (z b) (V.env (z c))))))) := by
    funext j
    match j with
    | 0 | 1 | 2 | 3 | 4 | 5 | _+6 => rfl
  rw [eq]
  exact Iff.rfl

theorem labelsCodeD (V : ZFCModel.{0}) (φ : Formula) (C E v x y q T k X F : Nat) :
    V.D (fun z => LabelsCode V φ (z C) (z E) (z v) (z x) (z y) (z q) (z T) (z k) (z X) (z F)) := by
  unfold LabelsCode
  repeat' first | apply dChecked | apply interpretedLabelsD | apply D.some | apply D.both

theorem labels_code_iff [Countable V.obj] (P : Presentation O) (code : LabelsFormula κ φ)
    (hv : O.valid v) :
    LabelsCode V φ P.carrier P.edges v x y q T k X F ↔ LocalLabels P κ v x y q T k X F := by
  have read (a b c) (ca : Checked V P.carrier k a) (cb : Checked V P.carrier X b)
      (cc : Checked V P.carrier F c) :
      InterpretedLabels V φ P.edges v x y q T a b c ↔ LocalLabels P κ v x y q T k X F := by
    unfold InterpretedLabels LocalLabels
    rw [always_iff P hv]
    refine forall_congr' fun _ => forall_congr' fun g => forall_congr' fun _ => ?_
    rw [check_eq P g ca,check_eq P g cb,check_eq P g cc]
    exact code _ (normalized P g) (g.name ∘
      push x (push y (push q (push T (push a (push b (V.env c)))))))
  constructor
  · rintro ⟨a,b,c,h,k,j,r⟩
    exact (read a b c h k j).mp r
  intro h
  obtain ⟨a,ca⟩ := labels_total V P.carrier k
  obtain ⟨b,cb⟩ := labels_total V P.carrier X
  obtain ⟨c,cc⟩ := labels_total V P.carrier F
  exact ⟨a,b,c,ca,cb,cc,(read a b c ca cb cc).mpr h⟩

end
end IU11121.Spectra.FreshRows
