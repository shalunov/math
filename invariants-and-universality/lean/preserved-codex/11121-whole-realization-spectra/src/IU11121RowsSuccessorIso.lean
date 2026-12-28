import IU11121RowsVisibleLift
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

variable [Countable V.obj] {gen : Generic D₀.order G₀}

variable {mk : V.mem k J}

theorem EmbeddedStep.successor (s : EmbeddedStep D₀ G₀ gen i κ) (mi : V.mem i J)
    (ms : V.mem (V.succ i) J)
    (fr : StageFrame book gen ms (FinalModel gen) (finalMap gen) (finalFilter gen)) :
    ∃ j : (extension s.tree s.coordinate).obj → (Before book gen ms).obj,
      BaseChange (extension s.tree s.coordinate) (Before book gen ms) j ∧
      Function.Surjective j ∧ ∀ x, fr.lift (j x) = s.after x := by
  let N := extension s.tree s.coordinate
  let M := Before book gen ms
  let g := prefix_generic gen ms
  let P := book.table.code (V.succ i) ms
  let a := check s.stage s.pref
  let b := check s.tree s.coordinate
  let G := filterObj s.stage s.pref
  let H := filterObj s.tree s.coordinate
  have ba := ground_change s.stage s.pref
  have bb := ground_change s.tree s.coordinate
  have bc := ba.comp bb
  have inside := filter_image s.stage s.pref (ι := b ∘ a) bb (fun _ => rfl)
  have row (x) : (∃ w, Valued N (b G) ((b ∘ a) x) w ∧ N.mem w H) ↔
      s.pref.name x ∈ CoordinateFilter D₀ G₀ i s.pref := by
    have val := (valued_name s.stage s.pref x).lift bb
    have co : ContainsFilter (extension s.stage s.pref) N b
        (CoordinateFilter D₀ G₀ i s.pref) H := filter_mem _ _
    refine Iff.trans ?_ (co.read bb (s.pref.name x))
    exact ⟨fun ⟨_,r,m⟩ => Eq.mp (congrArg (fun y => N.mem y H) (r.unique val)) m,fun m => ⟨_,val,m⟩⟩
  obtain ⟨A,t⟩ := successor_filter gen mi ms s.stage s.pref P bc (inside.read bc) row
  obtain ⟨u,bu,gu,_⟩ := evaluation_lift P g bc t
  obtain ⟨j,bj,gj⟩ := s.into mi book (ground_change P g)
    (visible_earlier gen ms ((V.mem_succ _ _).mpr (Or.inr rfl))) (before_filter book gen ms)
  have left : ∀ x, j (u x) = x :=
    lift_unique P g (bu.comp bj) (self_change M) (fun x => (congrArg j (gu x)).trans (gj x))
  have right : ∀ x, fr.lift (j x) = s.after x := by
    intro x
    have e : ∀ y, s.after (u y) = fr.lift y := by
      apply lift_unique P g (bu.comp s.tail) fr.base
      intro y
      exact (congrArg s.after (gu y)).trans ((s.commutes _).trans
        ((s.ground _).trans (fr.ground _).symm))
    have ux : u (j x) = x := bj.inject (left (j x))
    exact (e (j x)).symm.trans (congrArg s.after ux)
  exact ⟨j,bj,fun x => ⟨u x,left x⟩,right⟩

end
end IU11121.Spectra.FreshRows
