import IU11121RowsQueued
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

def Ages (V : ZFCModel.{0}) (F₀ h₀ F h : V.obj) :=
  V.sub F₀ F ∧
    (∀ i j, V.atPair h₀ i j → V.atPair h i (V.succ j)) ∧
    ∀ i, V.mem i F → ¬V.mem i F₀ → V.atPair h i V.empty

theorem update_ages (m₀ : V.Map h₀ F₀ V.omega) (sub : V.sub F₀ F) :
    ∃ h, V.Map h F V.omega ∧ Ages V F₀ h₀ F h := by
  obtain ⟨R,rr⟩ := V.relate F V.omega (push F₀ (push h₀ (V.env V.empty)))
    (fun z => (V.mem (z 0) (z 2) → ∃ j, V.atPair (z 3) (z 0) j ∧ z 1 = V.succ j) ∧
      (¬V.mem (z 0) (z 2) → z 1 = z 4)) (by sets16410)
  obtain ⟨h,mh,ev⟩ := select rr (by
    intro i mi
    by_cases m : V.mem i F₀
    · exact ⟨_,V.laws.infinity.1.2 _ (m₀.2 _ m).1,fun _ => ⟨_,(m₀.2 _ m).2,rfl⟩,
        fun no => (no m).elim⟩
    exact ⟨V.empty,V.laws.infinity.1.1,fun k => (m k).elim,fun _ => rfl⟩)
  refine ⟨h,mh,sub,?_,?_⟩
  · intro i j m
    have m₁ := (pair_domain m₀ m).1
    have m₂ := sub _ m₁
    obtain ⟨k,mk,eq⟩ := (ev _ m₂).1 m₁
    obtain rfl := (map_at m₀ m).symm.trans (map_at m₀ (show V.atPair h₀ i k from mk))
    rw [← show V.app h i = V.succ j from eq]
    exact (mh.2 _ m₂).2
  intro i mi no
  rw [← show V.app h i = V.empty from (ev _ mi).2 no]
  exact (mh.2 _ mi).2

theorem start_index (book : ScaleBook D₀) (mi : V.mem i J)
    (dp : Dom V.toSets p i) (age : V.atPair h i V.empty) :
    ReadyIndex D₀ book h p i := by
  obtain ⟨x,y,xy⟩ := book.complete _ mi
  refine ⟨mi,x,y,_,xy,age,V.laws.infinity.1.1,dp,?_⟩
  intro u _ G g _ j _ eq
  rw [(ground_change (book.table.code _ mi) g).empty] at eq
  exact ((extension (book.table.code _ mi) g).succ_ne j eq.symm).elim

theorem advance_index (step : MadeMove D₀ book h₀ p₀ p i)
    (m₀ : V.Map h₀ F₀ V.omega) (ages : Ages V F₀ h₀ F h) :
    ReadyIndex D₀ book h p i := by
  obtain ⟨mi,x,y,j,m,at',_,dp,mv⟩ := step
  have mj := (pair_domain m₀ at').2
  refine ⟨mi,x,y,_,m,ages.2.1 _ _ at',V.laws.infinity.1.2 _ mj,dp,?_⟩
  intro u pu G g ug k mk eq
  let P := book.table.code i mi
  let W := extension P g
  have bc := ground_change P g
  rw [bc.succ] at eq
  obtain rfl := W.succ_inj ((bc.nat j).mpr mj) mk eq
  obtain ⟨_,r,hr,_⟩ := mv u pu G g ug
  exact ⟨r,hr⟩

end
end IU11121.Spectra.FreshRows
