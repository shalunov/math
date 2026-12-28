import IU11121RowsAlarm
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

theorem FirstAlarm.shift (a : FirstAlarm V J Z μ I h x A r i)
    (std : StandardApp V) (sp : Space V J Z) (az : V.sub A Z)
    (kj : V.sub K J) (ctl : Controls V Z A K) (mx : V.mem x Z) (my : V.mem y Z)
    (pf : PrefixSet V I h)
    (eq : ∀ k, V.mem k K → V.mem k (V.app h i) → V.app x k = V.app y k) :
    FirstAlarm V J Z μ I h y A r i := by
  refine ⟨a.1,(alarm_eq std sp az kj ctl mx my eq).mp a.2.1,?_⟩
  intro j mj ji hit
  exact a.2.2 j mj ji ((alarm_eq std sp az kj ctl mx my
    (fun _ t m => eq _ t (pf.2 _ _ mj a.1 ji _ m))).mpr hit)

theorem FirstAlarm.unique (a : FirstAlarm V J Z μ I h x A r i)
    (b : FirstAlarm V J Z μ I h x A r j) (pf : PrefixSet V I h) : i = j := by
  rcases ord_compare (pf.1 _ a.1) (pf.1 _ b.1) with ji|ij
  · rcases ord_compare (pf.1 _ b.1) (pf.1 _ a.1) with ij|t
    · exact sub_eq (V:=V) ij ji
    exact (a.2.2 _ b.1 t b.2.1).elim
  exact (b.2.2 _ a.1 ij a.2.1).elim

theorem Clamp.undo (a : Clamp V K H s t u) (b : Clamp V K H t s v) :
    Clamp V K H u v s ∧ Clamp V K H v u t :=
  ⟨fun i mi => ⟨fun h => ((a i mi).1 h).symm,fun h => ((b i mi).2 h).symm⟩,
   fun i mi => ⟨fun h => ((b i mi).1 h).symm,fun h => ((a i mi).2 h).symm⟩⟩

def StopSwap (V : ZFCModel.{0}) (J Z μ K I h A r a u v : V.obj) :=
  ∃ s t x i, a = V.ordered s t ∧ V.mem x A ∧ V.sub s x ∧
    FirstAlarm V J Z μ I h x A r i ∧ Clamp V K (V.app h i) s t u ∧ Clamp V K (V.app h i) t s v

theorem stopSwapD (std : StandardApp V) (J Z μ K I h A r a u v : Nat) :
    V.D (fun z => StopSwap V (z J) (z Z) (z μ) (z K) (z I) (z h) (z A) (z r)
      (z a) (z u) (z v)) := by
  unfold StopSwap FirstAlarm Alarm Frozen Clamp
  solveTree11121 std

end
end IU11121.Spectra.FreshRows
