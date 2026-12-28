import IU11121RowsPlanAt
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

open IU16410.CohenRealization
variable {ι : V.obj → W.obj} {G₀ : Set V.obj}
variable {F₁ Z₁ w₁' J₁ : W.obj}

structure TrialRow (V : ZFCModel.{0}) (J L H f : V.obj) : Prop where
  pair : V.Product V.omega V.omega J
  sub : V.sub H L
  mapped : ∃ a, V.Map f V.omega a
  trials : FreshTrials V J L f
  disjoint : ∀ n i, V.mem n V.omega → V.mem i J → ¬ V.mem (V.app (V.app f n) i) H

theorem TrialRow.lift (row : TrialRow V J L H f) (bc : BaseChange V W ι) :
    TrialRow W (ι J) (ι L) (ι H) (ι f) := by
  obtain ⟨a,mf⟩ := row.mapped
  refine ⟨by rw [← bc.omega];exact bc.prod row.pair,(bc.sub _ _).mpr row.sub,
    ⟨ι a,by rw [← bc.omega];exact bc.map mf⟩,⟨?_,?_⟩,?_⟩
  · intro n mn
    obtain ⟨k,mk,rfl⟩ := bc.naturals mn
    rw [bc.app mf mk]
    obtain ⟨m,l⟩ := row.trials.1 _ mk
    exact ⟨bc.map m,bc.injOn m l⟩
  · intro K fin
    obtain ⟨k,kl,rfl⟩ := bc.finite_sub fin.1 fin.2
    obtain ⟨n,mn,away⟩ := row.trials.2 _ ⟨kl,bc.reflect_finite fin.2⟩
    refine ⟨_,(bc.nat _).mpr mn,?_⟩
    intro j mj
    obtain ⟨i,mi,rfl⟩ := (bc.members _ _).mp mj
    rw [bc.app mf mn,bc.app (row.trials.1 _ mn).1 mi,bc.mem]
    exact away _ mi
  intro n j mn mj
  obtain ⟨k,mk,rfl⟩ := bc.naturals mn
  obtain ⟨i,mi,rfl⟩ := (bc.members _ _).mp mj
  rw [bc.app mf mk,bc.app (row.trials.1 _ mk).1 mi,bc.mem]
  exact row.disjoint _ _ mk mi

theorem InClosure.lift (h : InClosure V L S w) (bc : BaseChange V W ι)
    (sub : ∀ z, V.mem z S → V.Map z L V.two) : InClosure W (ι L) (ι S) (ι w) := by
  obtain ⟨Z,sp⟩ := V.map_space L V.two
  exact ⟨bc.two ▸ bc.map h.1,bc.adherent sp (fun _ m => (sp _).mpr (sub _ m)) ((sp _).mpr h.1) h.2⟩

theorem SameBits.lift (h : SameBits V H y w) (bc : BaseChange V W ι)
    (sub : V.sub H L) (my : V.Map y L V.two) (mw : V.Map w L V.two) :
    SameBits W (ι H) (ι y) (ι w) := by
  intro i mi
  obtain ⟨j,m,rfl⟩ := (bc.members _ _).mp mi
  rw [bc.app my (sub _ m),bc.app mw (sub _ m),h _ m]

end
end IU11121.Spectra.FreshRows
