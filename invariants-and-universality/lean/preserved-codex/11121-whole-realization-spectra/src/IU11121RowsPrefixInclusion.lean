import IU11121RowsIterationBounds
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

theorem prefix_inclusion [Countable V.obj] (gen : Generic D₀.order G₀) (mi : V.mem i J)
    (hp : D₀.order.valid p) (hit : p ∈ PrefixFilter D₀ G₀ i) : p ∈ G₀ := by
  obtain ⟨q,gq,t,pt,le⟩ := hit
  obtain ⟨H,B,c,e,a,b,row⟩ := D₀.run.records i mi
  obtain ⟨_,vp,ext⟩ := ((D₀.coherent mi row).2 _ _).mp le
  have hq := gen.valid _ gq
  apply gen.weaker _ gq _
  refine refine_by_actions hp hq.1.1 (fun j d => ((prefix_dom pt).mp
    (ext.1 j d)).1) (condition_bounds hq) ?_
  intro j mj u v pu pv _
  refine ⟨(valid_prefix hq.1 mj pu).2,?_⟩
  intro d
  have ji := Supported.dom (J:=i) vp.1.1 d
  have pr := same_prefix pt ((ord_mem D₀.ord mi).1 _ ji) pu
  have ss : Supported V J q := hq.1.1
  rw [← ss.prefix_value pt (ext.1 _ d)]
  exact (ext.2 j ji u v pr pv).2 d

theorem prefix_equiv [Countable V.obj] (gen : Generic D₀.order G₀) (mi : V.mem i J)
    (hp : D₀.order.valid p) (small : ∀ j, Dom V.toSets p j → V.mem j i) :
    p ∈ PrefixFilter D₀ G₀ i ↔ p ∈ G₀ := by
  refine ⟨prefix_inclusion gen mi hp,fun gp => prefix_in gen mi gp ?_⟩
  intro z
  refine ⟨fun mz => ⟨mz,?_⟩,And.left⟩
  obtain ⟨S,X,_,_,mp⟩ := (show Supported V J p from hp.1.1)
  obtain ⟨j,mj,e⟩ := mp.1 z mz
  exact ⟨j,_,small _ ⟨_,(mp.2 _ mj).2⟩,e⟩

theorem support_of_reading {d : MeasuredIteration V Z J}
    (rd : FiniteReading d.presentation K p τ q B) :
    ∃ S, V.sub S J ∧ V.AtMost S V.omega ∧ ∀ n, V.mem n V.omega →
      ∀ w, V.mem w (V.app B n) → ∀ j, Dom V.toSets w j → V.mem j S := by
  have sl : Slalom V d.presentation.carrier B := ⟨rd.rows,rd.finite⟩
  obtain ⟨A,sub,sm,mem⟩ := sl.cover
  obtain ⟨S,s,h,ev⟩ := support_union (J:=J) sm (fun _ m =>
    ((d.presentation.valid _).mp (sub _ m)).1.1)
  exact ⟨S,s,h,fun n mn w mw j dj =>
    (ev j).mpr ⟨w,(mem _).mpr ⟨n,mn,mw⟩,dj⟩⟩

end
end IU11121.Spectra.FreshRows
