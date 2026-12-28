import IU11121RowsObservedTrace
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

open IU11122 (obs_congr obs_const obs_and obs_or obs_not obs_all obs_some obs_imp)

def CellRequires (V : ZFCModel.{0}) (c s i j b : V.obj) :=
  ∃ a n g P y, c = V.ordered a (V.ordered i (V.ordered n (V.ordered g P))) ∧
    V.sub a s ∧ V.atPair s i y ∧ V.atPair y j b ∧ ¬V.atPair g j b

def Demand (V : ZFCModel.{0}) (c t s e : V.obj) :=
  ∃ i j b l, CellRequires V c s i j b ∧ V.atPair t (V.ordered i j) l ∧ e = V.ordered l b

def PossibleWalk (V : ZFCModel.{0}) (c t s : V.obj) :=
  ∀ i j b, CellRequires V c s i j b → V.mem b V.two ∧ ∃ l, V.atPair t (V.ordered i j) l

def CellWalk (V : ZFCModel.{0}) (c t s z : V.obj) :=
  ∀ i j b, CellRequires V c s i j b → ∃ l, V.atPair t (V.ordered i j) l ∧ V.atPair z l b

theorem bit_by_cell (sub : V.sub p C) :
    BitWalk V p t z s ↔ ∀ c, V.mem c C → V.mem c p → CellWalk V c t s z := by
  constructor
  · intro w c _ m i j b r
    obtain ⟨a,n,g,P,y,rfl,h,sy,yj,no⟩ := r
    exact w a i n g P y j b m h sy yj no
  intro w a i n g P y j b e h sy yj no
  exact w _ (sub _ e) e i j b ⟨a,n,g,P,y,rfl,h,sy,yj,no⟩

theorem cell_requires_bits (mt : V.Map t K J) (mz : V.Map z J V.two)
    (pr : V.Product J V.two L) :
    CellWalk V c t s z ↔ PossibleWalk V c t s ∧
      ∀ e, V.mem e L → Demand V c t s e → V.mem e z := by
  constructor
  · intro h
    constructor
    · intro i j b k
      obtain ⟨l,a,d⟩ := h i j b k
      exact ⟨(pair_domain mz d).2,l,a⟩
    rintro _ _ ⟨i,j,b,l,k,a,rfl⟩
    obtain ⟨r,h',d⟩ := h i j b k
    exact (map_at mt h').symm.trans (map_at mt a) ▸ d
  rintro ⟨ok,r⟩ i j b k
  obtain ⟨mb,l,a⟩ := ok i j b k
  exact ⟨l,a,r _ ((pr _).mpr ⟨_,_,(pair_domain mt a).2,mb,rfl⟩) ⟨i,j,b,l,k,a,rfl⟩⟩

theorem observe_edge (law : Data V J X b c g μ) (mi : V.mem i J) (a : V.obj) :
    IU11122.Observed V X b (fun z => V.atPair z i a) := by
  obtain ⟨e,h⟩ := V.cut X (push i (V.env a)) (fun v => V.atPair (v 0) (v 1) (v 2))
    (by sets16410)
  refine ⟨e,law.field ((law.led.1 _).mpr ⟨fun _ m => ((h _).mp m).1,_,
    Forcing.finite_singleton V.laws mi,?_⟩),fun _ m => (h _).trans (and_iff_right m)⟩
  intro u v mu mv hs
  exact (h _).trans ((and_congr (iff_of_true mu mv)
    (hs _ a ((singleton_iff V.laws _ _).mpr rfl))).trans (h _).symm)

theorem observe_cell_walk (_std : StandardApp V) (law : Data V J X b c g μ)
    (sm : V.AtMost J V.omega) (mt : V.Map t K J) (u s : V.obj) :
    IU11122.Observed V X b (fun z => CellWalk V u t s z) := by
  have mtwo : V.mem V.two V.omega :=
    V.laws.infinity.1.2 _ (V.laws.infinity.1.2 _ V.laws.infinity.1.1)
  obtain ⟨L,sl,pr⟩ := small_box sm (sub_bound (V.omega_ord.1 _ mtwo))
  have d : Question V X L (fun e z => Demand V u t s e → V.mem e z) :=
    V.relate L X (push u (push t (V.env s)))
      (fun v => Demand V (v 2) (v 3) (v 4) (v 0) → V.mem (v 0) (v 1))
      (by unfold Demand CellRequires; solveTree11121 _std)
  have sig := law.probability.1
  refine obs_congr (obs_and sig (obs_const sig (PossibleWalk V u t s)) (d.all sig sl ?_))
    (fun _ m => (cell_requires_bits mt ((law.alg.1 _).mp m) pr).symm)
  intro e me
  obtain ⟨i,a,mi,_,rfl⟩ := (pr _).mp me
  exact obs_imp sig _ (observe_edge law mi a)

end
end IU11121.Spectra.FreshRows
