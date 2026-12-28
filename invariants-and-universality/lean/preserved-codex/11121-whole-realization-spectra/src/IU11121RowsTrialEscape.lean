import IU11121RowsGenericSection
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
variable {R : V.obj} {side : Bool}

open IU11121 (PosRat RatLT)
variable {z₀ z₁ l₀ r₀ l₁ r₁ l₂ r₂ : V.obj}

variable {d₀ d₁ w₀ w₁ U₀ U₁ : V.obj}

variable {b' c' g' : V.obj}

theorem omitted_fraction (P : Data V J Z b c g μ) (pos : IU11121.Positive V.toSets b μ S) :
    ∃ a d : Iℕ V, 0 < a ∧ a < d ∧ ¬ V.mem (frac a d) (V.app μ (omitE V Z S)) := by
  let B := omitE V Z S
  have al := sigma_field P.probability.1
  have mb := inO al al.2.1 pos.1
  have small : ¬ V.sub (V.app μ Z) (V.app μ B) := by
    intro le
    have eq := sub_eq (V:=V) (P.mono mb al.2.1 (P.sub mb)) le
    have df : IU11121.Diff V.toSets Z S B := onO _ _ _
    have same : omitE V Z B = S := V.laws.ext _ _ fun _ =>
      (onO _ _ _ _).trans (double_diff (P.sub pos.1) df _).symm
    exact pos.2 (same ▸ (complement_zero_iff P.probability mb).mpr eq)
  by_contra no
  apply small
  intro q mq
  obtain ⟨pq,lt⟩ := (P.probability.2.2.2.2.1 _).mp mq
  obtain ⟨a,d,pa,pd,rfl⟩ := read_pos pq
  have ad := (frac_lt (A:=a) (C:=1) pd ProductSpace.N.one_pos).mp lt
  rw [mul_one,one_mul] at ad
  exact Classical.byContradiction fun n => no ⟨a,d,pa,ad,n⟩

theorem positive_excess (P : Data V J Z b c g μ) (ma : V.mem A b) (ms : V.mem S b)
    (no : ¬ V.sub (V.app μ A) (V.app μ S)) :
    ∃ E, IU11121.Positive V.toSets b μ E ∧ IU11121.Diff V.toSets A S E := by
  obtain ⟨D,cap⟩ := intersection V.laws A S
  obtain ⟨E,df⟩ := difference V.laws A D
  have md := P.cap ma ms cap
  obtain ⟨me,ad⟩ := difference_law P.probability ma md (fun _ m => ((cap _).mp m).1) df
  refine ⟨E,⟨me,?_⟩,?_⟩
  · intro e
    apply no
    have eq := (amount_read (⟨_,P.cut md⟩ : Amount V) ⟨_,P.cut me⟩ ⟨_,P.cut ma⟩).mp ad
    rw [show (⟨_,P.cut me⟩ : Amount V) = 0 from amount_eq e,add_zero] at eq
    rw [← show V.app μ D = V.app μ A from congrArg Amount.val eq]
    exact P.mono md ms (fun _ m => ((cap _).mp m).2)
  intro z
  rw [df,cap]
  exact and_congr_right fun m => not_congr (and_iff_right m)

end
end IU11121.Spectra.FreshRows
