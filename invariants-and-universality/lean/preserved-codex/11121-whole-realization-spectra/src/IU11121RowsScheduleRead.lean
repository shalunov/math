import IU11121RowsScheduleCode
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

theorem schedule_iff [Countable V.obj] (fr : MoveFormula .random φ)
    (fs : MoveFormula .star ψ) (book : ScaleBook D₀) :
    ScheduleRule V φ ψ (scheduleEnv D₀ book r X) n f y ↔
      Scheduled D₀ book r X n f y := by
  constructor
  · rintro ⟨p,F,h,a,S,B,D,eq,xd,e,sf,sj,dom,inj,mh,fin,sb,fb,cover,queued,zero,prior⟩
    have pr := (D₀.presentation.edge p r).mp e
    refine ⟨p,F,h,a,S,B,D,eq,xd,pr,sf,sj,⟨dom,inj⟩,mh,fin,sb,fb,
      (edge_cover D₀.presentation).mp cover,queued,zero,?_⟩
    intro l t T u v Y H m
    obtain ⟨le,w⟩ := prior l t T u v Y H m
    have pt := (D₀.presentation.edge p t).mp le
    refine ⟨pt,?_⟩
    intro nl
    obtain ⟨age,moves⟩ := w nl
    exact ⟨age,fun i mi => (marked_iff fr fs book
      (show V.mem i J from sj _ (sf _ mi)) pt.2.1 pr.1).mp (moves _ mi)⟩
  rintro ⟨p,F,h,a,S,B,D,eq,xd,pr,sf,sj,⟨dom,inj⟩,mh,fin,sb,fb,cover,queued,zero,prior⟩
  refine ⟨p,F,h,a,S,B,D,eq,xd,(D₀.presentation.edge _ _).mpr pr,sf,sj,dom,inj,mh,fin,sb,fb,
    (edge_cover D₀.presentation).mpr cover,queued,zero,?_⟩
  intro l t T u v Y H m
  obtain ⟨pt,w⟩ := prior l t T u v Y H m
  refine ⟨(D₀.presentation.edge _ _).mpr pt,?_⟩
  intro nl
  obtain ⟨age,moves⟩ := w nl
  exact ⟨age,fun i mi => (marked_iff fr fs book (sj _ (sf _ mi)) pt.2.1 pr.1).mpr (moves _ mi)⟩

def Schedule (d : MeasuredIteration V Z J) (book : ScaleBook d) (r X n f : V.obj) :=
  (∃ Y, V.Map f n Y) ∧ ∀ l, V.mem l n → ∀ u, Forcing.Prefix V.toSets f l u →
    Scheduled d book r X l u (V.app f l)

theorem Schedule.prior (h : Schedule D₀ book r X n f) (mn : V.mem n V.omega)
    (ml : V.mem l n) (pu : Forcing.Prefix V.toSets f l u) :
    Schedule D₀ book r X l u := by
  obtain ⟨Y,mf⟩ := h.1
  have cut := prefix_map pu mf ((ord_mem V.omega_ord mn).1 _ ml)
  refine ⟨⟨_,cut.1⟩,?_⟩
  intro k mk v pv
  rw [cut.2 _ mk]
  exact h.2 _ ((ord_mem V.omega_ord mn).1 _ ml _ mk) _
    (prefix_cut pu pv ((ord_mem V.omega_ord (V.omega_ord.1 _ mn _ ml)).1 _ mk))

end
end IU11121.Spectra.FreshRows
