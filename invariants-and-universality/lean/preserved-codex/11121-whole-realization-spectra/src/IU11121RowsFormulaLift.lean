import IU11121RowsObserve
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


variable (R : RandomOver V W k)
theorem lifted_any (a : V.obj) (test : W.obj → Prop) :
    (∃ y, W.mem y (R.old a) ∧ test y) ↔ ∃ x, V.mem x a ∧ test (R.old x) := by
  constructor
  · rintro ⟨y,my,ty⟩
    obtain ⟨x,mx,rfl⟩ := (R.membership a y).mp my
    exact ⟨x,mx,ty⟩
  exact fun ⟨x,mx,tx⟩ => ⟨_,(lift_mem R _ _).mpr mx,tx⟩

theorem lifted_all (a : V.obj) (test : W.obj → Prop) :
    (∀ y, W.mem y (R.old a) → test y) ↔ ∀ x, V.mem x a → test (R.old x) := by
  refine ⟨fun h x mx => h _ ((lift_mem R _ _).mpr mx),?_⟩
  intro h y my
  obtain ⟨x,mx,rfl⟩ := (R.membership a y).mp my
  exact h x mx

theorem lifted_formula (L A n : V.obj) (bit : W.obj → Prop) :
    FormulaPass W (R.old L) (R.old A) (R.old n) bit ↔
      FormulaPass V L A n (fun r => bit (R.old r)) := by
  unfold FormulaPass
  rw [← lift_omega R,lifted_all]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro _
  rw [lifted_any]
  apply exists_congr
  intro m
  rw [lifted_any]
  apply and_congr Iff.rfl
  apply exists_congr
  intro Z
  rw [lifted_any]
  apply and_congr Iff.rfl
  apply exists_congr
  intro H
  rw [slot_iff,slot_iff,lifted_all]
  unfold Triple
  rw [← lift_ordered R,← lift_ordered R,← lift_ordered R,lift_edge]
  simp only [lift_mem]

theorem lifted_enum (en : IU11122.Enumerated V L) :
    IU11122.Enumerated W (R.old L) := by
  obtain ⟨u,mu,ou⟩ := en
  rw [IU11122.Enumerated,← lift_omega R]
  refine ⟨_,(lift_map R mu).1,?_⟩
  intro z mz
  obtain ⟨a,ma,rfl⟩ := (R.membership _ _).mp mz
  obtain ⟨n,mn,rfl⟩ := ou a ma
  exact ⟨_,(lift_mem R _ _).mpr mn,(lift_map R mu).2 _ mn⟩

end
end IU11121.Spectra.FreshRows
