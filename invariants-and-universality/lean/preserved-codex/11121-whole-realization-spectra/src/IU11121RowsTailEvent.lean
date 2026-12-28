import IU11121RowsTrialMeasure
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

def TailClear (V : ZFCModel.{0}) (Z F i A : V.obj) :=
  ∀ x, V.mem x A ↔ V.mem x Z ∧ ∀ j, V.mem j V.omega → V.sub i j → ¬ V.mem x (V.app F j)

theorem tail_clear (std : StandardApp V) (sig : Sigma V.toSets Z b)
    (mf : V.Map F V.omega b) (i : V.obj) :
    ∃ A, V.mem A b ∧ TailClear V Z F i A := by
  obtain ⟨R,rr⟩ := V.relate V.omega b (push F (V.env i))
    (fun z => (V.sub (z 3) (z 0) ∧ z 1 = V.app (z 2) (z 0)) ∨
      (¬V.sub (z 3) (z 0) ∧ z 1 = V.empty)) (by solveTree11121 std)
  obtain ⟨g,mg,ev⟩ := select rr (by
    intro j mj
    by_cases h : V.sub i j
    · exact ⟨_,(mf.2 _ mj).1,.inl ⟨h,rfl⟩⟩
    exact ⟨_,sigma_empty sig,.inr ⟨h,rfl⟩⟩)
  obtain ⟨u,mu,un⟩ := union_event sig mg
  obtain ⟨A,diff⟩ := difference V.laws Z u
  refine ⟨A,sig.2.2.1 _ _ _ sig.2.1 mu diff,?_⟩
  intro x
  rw [diff,un]
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · intro no j mj ij m
    have e : V.app g j = V.app F j := ((ev _ mj).resolve_right (fun h => h.1 ij)).2
    exact no ⟨j,mj,e.symm ▸ m⟩
  rintro h ⟨j,mj,m⟩
  rcases ev _ mj with ⟨ij,e⟩|⟨_,e⟩
  · exact h _ mj ij (e ▸ m)
  exact V.laws.empty_spec x (e ▸ m)

theorem tail_sequence (std : StandardApp V) (sig : Sigma V.toSets Z b) (mf : V.Map F V.omega b) :
    ∃ G, V.Map G V.omega b ∧ Inc V.toSets G ∧
      ∀ i, V.mem i V.omega → TailClear V Z F i (V.app G i) := by
  obtain ⟨R,rr⟩ := V.relate V.omega b (push Z (V.env F))
    (fun z => TailClear V (z 2) (z 3) (z 0) (z 1)) (by unfold TailClear; solveTree11121 std)
  obtain ⟨G,mg,ev⟩ := select rr (fun i _ => tail_clear std sig mf i)
  refine ⟨G,mg,?_,ev⟩
  intro i mi x mx
  obtain ⟨mz,no⟩ := (ev _ mi _).mp mx
  exact (ev _ (V.laws.infinity.1.2 _ mi) _).mpr ⟨mz,fun _ mj le =>
    no _ mj (fun _ m => le _ ((V.mem_succ _ _).mpr (.inl m)))⟩

end
end IU11121.Spectra.FreshRows
