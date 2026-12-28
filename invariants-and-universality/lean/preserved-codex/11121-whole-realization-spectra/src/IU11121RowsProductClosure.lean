import IU11121RowsFiniteWindows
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

variable {Z' b' c' g' μ' : W.obj}

def ProductClosure (V : ZFCModel.{0}) (J Z S A : V.obj) :=
  ∀ w, V.mem w A ↔ V.mem w Z ∧ Adherent V J S w

theorem closure_bound (std : StandardApp V) (law : Data V J Z b c g μ)
    (cnt : V.AtMost J V.omega) (sz : V.sub S Z) (cx : IU11121.Cut V.toSets x)
    (lo : ∀ K U, FiniteSubset V.toSets K J → Neighborhood V Z S K U → V.sub x (V.app μ U)) :
    ∃ A, V.mem A b ∧ ProductClosed V Z c A ∧ ProductClosure V J Z S A ∧ V.sub x (V.app μ A) := by
  obtain ⟨L,win⟩ := finite_windows cnt
  obtain ⟨f,mf,ev⟩ := neighborhood_sequence law sz win
  have mb : V.Map f V.omega b := ⟨mf.1,fun _ m => ⟨law.field (mf.2 _ m).1,(mf.2 _ m).2⟩⟩
  obtain ⟨A,ma,bd,h⟩ := limsup_lower std law mb cx
    (fun i mi => ⟨i,mi,fun _ m => m,lo _ _ (win.2.1 _ mi) (ev _ mi)⟩)
  have read : ProductClosure V J Z S A := by
    intro w
    rw [h]
    apply and_congr_right
    intro mw
    constructor
    · intro freq K fk
      obtain ⟨i,mi,up⟩ := win.2.2 _ fk
      obtain ⟨j,mj,ij,hit⟩ := freq _ mi
      obtain ⟨x,mx,eq⟩ := ((ev j mj).read law.alg.1 sz (win.2.1 _ mj).1 mw).mp hit
      exact ⟨x,mx,fun _ m => eq _ (up _ mj ij _ m)⟩
    intro hit i mi
    exact ⟨i,mi,fun _ m => m,((ev _ mi).read law.alg.1 sz (win.2.1 _ mi).1 mw).mpr (hit _ (win.2.1 _ mi))⟩
  refine ⟨A,ma,?_,read,bd⟩
  obtain ⟨O,df⟩ := difference V.laws Z A
  refine ⟨O,?_,double_diff (law.sub ma) df⟩
  obtain ⟨R,rr⟩ := V.relate V.omega c (push f (V.env Z))
    (fun z => ∃ U, V.atPair (z 2) (z 0) U ∧ IU11121.Diff V.toSets (z 3) U (z 1))
    (by unfold IU11121.Diff; sets16410)
  change V.Rel V.omega c R (fun i D => ∃ U, V.atPair f i U ∧ IU11121.Diff V.toSets Z U D) at rr
  obtain ⟨G,mg,e⟩ := select rr (by
    intro i mi
    obtain ⟨D,d⟩ := difference V.laws Z (V.app f i)
    exact ⟨D,(law.led.1 _).mpr (local_diff (local_full V J Z)
      ((law.led.1 _).mp (mf.2 _ mi).1) d),_,(mf.2 _ mi).2,d⟩)
  apply opens_unions law.led.1 mg (fun _ t => opens_basic (mg.2 _ t).1)
  intro w
  rw [df]
  constructor
  · rintro ⟨mw,no⟩
    by_contra miss
    apply no
    apply (h _).mpr
    refine ⟨mw,?_⟩
    intro i mi
    obtain ⟨U,pair,d⟩ := e _ mi
    refine ⟨i,mi,fun _ m => m,?_⟩
    rw [map_at mf pair]
    exact Classical.byContradiction fun n => miss ⟨i,mi,(d _).mpr ⟨mw,n⟩⟩
  rintro ⟨i,mi,hit⟩
  obtain ⟨U,pair,d⟩ := e _ mi
  obtain ⟨mw,no⟩ := (d _).mp hit
  refine ⟨mw,fun m => no ?_⟩
  rw [← map_at mf pair]
  exact ((ev _ mi).read law.alg.1 sz (win.2.1 _ mi).1 mw).mpr (((read _).mp m).2 _ (win.2.1 _ mi))

end
end IU11121.Spectra.FreshRows
