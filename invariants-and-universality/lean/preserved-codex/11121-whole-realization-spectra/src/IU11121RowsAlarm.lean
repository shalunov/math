import IU11121RowsFrozenLocal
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

variable {Z' b' c' g' μ' : W.obj}

def Alarm (V : ZFCModel.{0}) (J Z μ H x A r : V.obj) :=
  ∃ B, Frozen V J Z H x A B ∧ ¬ V.mem r (V.app μ B)

theorem alarmD (std : StandardApp V) (J Z μ H x A r : Nat) :
    V.D (fun t => Alarm V (t J) (t Z) (t μ) (t H) (t x) (t A) (t r)) := by
  unfold Alarm Frozen Clamp
  solveTree11121 std

theorem Frozen.alarm (fr : Frozen V J Z H x A B) :
    Alarm V J Z μ H x A r ↔ ¬ V.mem r (V.app μ B) := by
  constructor
  · rintro ⟨C,h,n⟩
    rwa [show B = C from V.laws.ext _ _ fun _ => (fr _).trans (h _).symm]
  exact fun n => ⟨B,fr,n⟩

theorem alarm_eq (std : StandardApp V) (sp : Space V J Z) (az : V.sub A Z)
    (kj : V.sub K J) (ctl : Controls V Z A K) (mx : V.mem x Z) (my : V.mem y Z)
    (eq : ∀ i, V.mem i K → V.mem i H → V.app x i = V.app y i) :
    Alarm V J Z μ H x A r ↔ Alarm V J Z μ H y A r := by
  obtain ⟨B,fb⟩ := frozen std J Z H x A
  obtain ⟨C,fc⟩ := frozen std J Z H y A
  rw [fb.alarm,fc.alarm,fb.equal fc sp mx my az kj ctl eq]

def PrefixSet (V : ZFCModel.{0}) (I h : V.obj) :=
  (∀ i, V.mem i I → V.Ordinal i) ∧
    ∀ i j, V.mem i I → V.mem j I → V.mem i j → V.sub (V.app h i) (V.app h j)

def FirstAlarm (V : ZFCModel.{0}) (J Z μ I h x A r i : V.obj) :=
  V.mem i I ∧ Alarm V J Z μ (V.app h i) x A r ∧
    ∀ j, V.mem j I → V.mem j i → ¬ Alarm V J Z μ (V.app h j) x A r

theorem first_alarm (std : StandardApp V)
    (ex : ∃ i, V.mem i I ∧ Alarm V J Z μ (V.app h i) x A r) :
    ∃ i, FirstAlarm V J Z μ I h x A r i := by
  obtain ⟨D,d⟩ := V.cut I (push J (push Z (push μ (push h (push x (push A (V.env r)))))))
    (fun z => Alarm V (z 1) (z 2) (z 3) (V.app (z 4) (z 0)) (z 5) (z 6) (z 7))
    (by unfold Alarm Frozen Clamp;solveTree11121 std)
  change ∀ i, V.mem i D ↔ V.mem i I ∧ Alarm V J Z μ (V.app h i) x A r at d
  obtain ⟨j,mj⟩ := ex
  obtain ⟨i,m,first⟩ := V.laws.foundation D (nonempty_set ((d _).mpr mj))
  exact ⟨i,((d _).mp m).1,((d _).mp m).2,fun _ mt lt bad => first _ lt ((d _).mpr ⟨mt,bad⟩)⟩

end
end IU11121.Spectra.FreshRows
