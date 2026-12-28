import IU11121RowsTraceLocal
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

variable {gen : Generic D₀.order G₀}

variable {mk : V.mem k J}

open IU11121 (Ratio PosRat RatLT Inc FiniteSubset Cylinder Generated Diff UnionSeq)

variable {it : MeasuredIteration V Z V.omegaTwo}

open IU11121 (Meas Pre ProdSet Probability UnionOf)

variable {Z' b' c' g' μ' O₁ a' : W.obj}

theorem BaseChange.down_local (h : BaseChange V W ι) (sp : Space V J X)
    (sp' : Space W (ι J) Z') (evt : Local W (ι J) Z' A₁) :
    ∃ B, Local V J X B ∧ ∀ x, V.mem x X → (W.mem (ι x) A₁ ↔ V.mem x B) := by
  obtain ⟨ax,L,fin,ctl⟩ := evt
  obtain ⟨K,kj,rfl⟩ := h.finite_sub fin.1 fin.2
  obtain ⟨U,tab⟩ := tabulate W (ι K) A₁
  obtain ⟨Y,sy⟩ := V.map_space K V.two
  have fs := h.finite_space (h.reflect_finite fin.2) sy
  have su : W.sub U (ι Y) := fun _ m => (fs _).mpr ((tab _).mp m).1
  obtain ⟨T,_,rfl⟩ := h.finite_sub su (table_small fin.2 tab)
  obtain ⟨B,rb⟩ := V.cut X (V.env T) (fun z => ∃ t, V.mem t (z 1) ∧ V.sub t (z 0)) (by sets16410)
  have tr (x) (m : V.mem x X) : W.mem (ι x) A₁ ↔ V.mem x B := by
    rw [table_reads sp' ax fin.1 ctl tab,rb]
    constructor
    · rintro ⟨_,u,mu,s⟩
      obtain ⟨t,mt,rfl⟩ := (h.members _ _).mp mu
      exact ⟨m,t,mt,(h.sub _ _).mp s⟩
    rintro ⟨_,t,mt,s⟩
    exact ⟨h.bit_space sp sp' (show V.sub X X from fun _ k => k) _ ((h.mem _ _).mpr m),_,
      (h.mem _ _).mpr mt,(h.sub _ _).mpr s⟩
  refine ⟨B,⟨fun _ m => ((rb _).mp m).1,K,⟨kj,h.reflect_finite fin.2⟩,?_⟩,tr⟩
  intro x y mx my eq
  rw [← tr _ mx,← tr _ my]
  have sz := h.bit_space sp sp' (show V.sub X X from fun _ k => k)
  apply ctrl_app sp' fin.1 ctl (sz _ ((h.mem _ _).mpr mx)) (sz _ ((h.mem _ _).mpr my))
  intro j mj
  obtain ⟨i,mi,rfl⟩ := (h.members _ _).mp mj
  rw [h.app ((sp _).mp mx) (kj _ mi),h.app ((sp _).mp my) (kj _ mi)]
  exact congrArg ι (map_at ((sp _).mp mx) ((eq _ _ mi).mpr (((sp _).mp my).2 _ (kj _ mi)).2))

def RosterLift (V : ZFCModel.{0}) (Y c X a r : V.obj) :=
  V.Map r V.omega c ∧ V.Onto r V.omega c ∧ V.sub X Y ∧
  ∀ i, V.mem i V.omega → ∀ x, V.mem x X →
    (V.mem x (V.app r i) ↔ V.mem x (V.app a i))

end
end IU11121.Spectra.FreshRows
