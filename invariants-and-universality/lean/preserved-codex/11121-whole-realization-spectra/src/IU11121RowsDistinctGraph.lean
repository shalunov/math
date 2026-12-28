import IU11121RowsDistinctStep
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

theorem distinct_graph (cc : V.AtMost C V.omegaTwo) (ne : ∃ H, V.mem H C)
    (mp : V.Map p X Y) (sub : V.sub D X) (pl : Plentiful V C D p Y) :
    ∃ A, V.sub A D ∧ V.InjOn p A ∧ ∀ H, V.mem H C → ∃ z, V.mem z H ∧ V.mem z A := by
  obtain ⟨a,ma,oa⟩ := onto_of_small cc ne
  obtain ⟨f,hf⟩ := distinct_history ma mp sub pl
  obtain ⟨_,mf⟩ := hf.1
  have read (i) (mi : V.mem i V.omegaTwo) :
      V.mem (V.app f i) (V.app a i) ∧ V.mem (V.app f i) D ∧
      ∀ j, V.mem j i → V.app p (V.app f j) ≠ V.app p (V.app f i) := by
    obtain ⟨g,z,pr,t,U,x,mU,mz,dz,zx,r⟩ := hf.2 _ mi
    change V.atPair p z x at zx
    rw [map_at mf t,map_at ma mU,map_at mp zx]
    refine ⟨mz,dz,?_⟩
    intro j m e
    have mj := V.laws.omegaTwo_spec.1.1.1 _ mi _ m
    obtain ⟨_,_,_,l,_,_,_,_,k,_⟩ := hf.2 _ mj
    have d : V.mem (V.app f j) D := by rw [map_at mf l];exact k
    exact r j _ m ((prefix_at pr).mpr ⟨(mf.2 _ mj).2,m⟩) (e ▸ (mp.2 _ (sub _ d)).2)
  obtain ⟨A,ha⟩ := V.cut D (push f (V.env V.omegaTwo))
    (fun e => ∃ i, V.mem i (e 2) ∧ V.atPair (e 1) i (e 0)) (by sets16410)
  refine ⟨A,fun _ m => ((ha _).mp m).1,?_,?_⟩
  · intro x y mx my e
    obtain ⟨_,i,mi,h⟩ := (ha _).mp mx
    obtain ⟨_,j,mj,k⟩ := (ha _).mp my
    change V.atPair f i x at h
    change V.atPair f j y at k
    rw [← map_at mf h,← map_at mf k] at e ⊢
    rcases V.laws.omegaTwo_spec.1.1.2.2 _ _ mi mj with rfl|m|m
    · rfl
    · exact ((read _ mj).2.2 i m e).elim
    exact ((read _ mi).2.2 j m e.symm).elim
  intro H mh
  obtain ⟨i,mi,rfl⟩ := oa _ mh
  exact ⟨_,(read _ mi).1,(ha _).mpr ⟨(read _ mi).2.1,i,mi,(mf.2 _ mi).2⟩⟩

end
end IU11121.Spectra.FreshRows
