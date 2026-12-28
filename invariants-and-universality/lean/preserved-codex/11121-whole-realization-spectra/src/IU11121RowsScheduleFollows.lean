import IU11121RowsNamesAligned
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

theorem Records.follows (re : Records D₀ book r X f g)
    (sc : Schedule D₀ book r X V.omega f)
    (mg : V.Map g V.omega Y) (mi : V.mem i J)
    (first : HasAge V f i α.val V.empty) :
    FollowCoordinate D₀ book g i mi α := by
  have run (n : Iℕ V) := re.at_age sc (α:=α+n) (sc.every_age first n)
  have present (n : Iℕ V) := (run n).1
  refine ⟨present,?_⟩
  intro x y m a b le u pu G₁ gen ug
  let P := book.table.code i mi
  have sp (n : Iℕ V) : Supported V J (V.app g n.val) := (re.valid n).1.1
  obtain ⟨h,mh,ev⟩ := delayed_sequence mg α present
    (fun n => (re.valid n).2 i) sp
  have move (c : Iℕ V) (lc : c ≤ b) :
      ∃ t : Iℕ V, α+c=t+1 ∧ TreeMove (extension P gen) (Forcing.kind V.toSets Z i)
        (gen.name x) (gen.name y) (gen.name (D₀.stages i).carrier)
        (gen.name (V.app (V.app g t.val) i)) (gen.name (V.app h c.val)) (check P gen c.val) := by
    obtain ⟨t,ht,step⟩ := (run c).2
    obtain ⟨v,pv⟩ := prefix_exists V (V.app g (α+c).val) i
    have ref := re.descending (α+c) (α+b) (by gcongr)
    have vg := gen.weaker u ug v (ref.2.2.2 i mi u v pu pv).1
    rw [ev c]
    exact ⟨t,ht,step x y m mi v pv _ gen vg⟩
  dsimp only
  rw [← ev a,← ev b]
  refine names_aligned P gen x y (D₀.stages i).carrier mh le ?_ ?_
  · obtain ⟨_,_,_,_,ready,_⟩ := move a le
    exact Aligned.self ready
  intro c l
  obtain ⟨t,eq,mv⟩ := move (c+1) (step_le.mpr l)
  rw [← add_assoc] at eq
  have et : α+c = t := add_right_cancel eq
  subst t
  rw [ev c]
  have bc := ground_change P gen
  exact mv.aligned ((bc.nat _).mpr c.num) (by rw [next_val,bc.succ])

theorem Records.run (re : Records D₀ book r X f g)
    (sc : Schedule D₀ book r X V.omega f)
    (mg : V.Map g V.omega Y) :
    IterationRun D₀ book g := by
  refine ⟨⟨_,mg⟩,re.valid,re.descending,?_⟩
  rintro i mi ⟨a,d⟩
  obtain ⟨_,_,_,_,_,e⟩ := re _ a.num
  obtain ⟨b,first⟩ := sc.first_age (α:=a) e d
  exact ⟨b,re.follows sc mg mi first⟩

end
end IU11121.Spectra.FreshRows
