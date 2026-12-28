import IU11121RowsStemFormula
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

theorem initial_inclusion [Countable V.obj] (d : MeasuredIteration V Z J)
    (mi : V.mem i J) (hp : (d.stages i).forcing.valid p) :
    d.order.valid p ∧ Supported V i p := by
  obtain ⟨_,_,_,_,_,_,row⟩ := d.run.records i mi
  obtain ⟨val,_⟩ := ((d.coherent mi row).1 _).mp hp
  have sp : Supported V i p := val.1
  have sup : Supported V J p := by
    obtain ⟨s,r,sub,sm,m⟩ := sp
    exact ⟨s,r,join_sub (V:=V) sub (d.ord.1 _ mi),sm,m⟩
  have top : d.order.valid V.empty := segment_starts d.starts d.names
  have bound := splice_bounds mi top hp sp.full (by
    intro j no x
    exact ⟨fun m => (no (sp.dom ⟨_,m⟩)).elim,fun m => (V.laws.empty_spec _ m).elim⟩)
  have act : ActionRule V J d.stages p V.empty := by
    intro j _ u _ pu _ _
    exact ⟨fun h => (valid_prefix val (sp.dom h) pu).2 h,
      fun ⟨_,m⟩ => (V.laws.empty_spec _ m).elim⟩
  exact ⟨(refine_by_actions top sup (fun _ ⟨_,m⟩ => (V.laws.empty_spec _ m).elim)
    bound act).1,sp⟩

theorem below_initial [Countable V.obj] (d : MeasuredIteration V Z J)
    (mi : V.mem i J) (hq : d.order.valid q) (pr : Forcing.Prefix V.toSets q i u)
    (le : Forcing.Refines (d.stages i).forcing u p) :
    Forcing.Refines d.order q p := by
  obtain ⟨hp,sp⟩ := initial_inclusion d mi le.2.1
  obtain ⟨_,_,_,_,_,_,row⟩ := d.run.records i mi
  have ext := (((d.coherent mi row).2 _ _).mp le).2.2
  have sq : Supported V J q := hq.1.1
  refine refine_by_actions hp sq (fun _ m => ((prefix_dom pr).mp
    (ext.1 _ m)).1) (condition_bounds hq) ?_
  intro j mj a b pa pb _
  refine ⟨(valid_prefix hq.1 mj pa).2,?_⟩
  intro m
  have ji := sp.dom m
  have ua := same_prefix pr ((ord_mem d.ord mi).1 _ ji) pa
  rw [← sq.prefix_value pr (ext.1 _ m)]
  exact (ext.2 j ji _ _ ua pb).2 m

theorem initial_refines [Countable V.obj] (d : MeasuredIteration V Z J)
    (mi : V.mem i J) (le : Forcing.Refines (d.stages i).forcing q p) :
    Forcing.Refines d.order q p := by
  obtain ⟨hq,sq⟩ := initial_inclusion d mi le.1
  exact below_initial d mi hq sq.full le

end
end IU11121.Spectra.FreshRows
