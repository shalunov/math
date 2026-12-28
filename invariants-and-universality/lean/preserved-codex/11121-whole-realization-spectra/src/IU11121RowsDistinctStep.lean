import IU11121RowsCompactSize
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

def DistinctStep (V : ZFCModel.{0}) : GroundStep V :=
  fun e i f z => ∃ C x, V.atPair (e 0) i C ∧ V.mem z C ∧ V.mem z (e 1) ∧
    V.atPair (e 2) z x ∧ ∀ j w, V.mem j i → V.atPair f j w → ¬ V.atPair (e 2) w x

theorem distinct_step_code (V : ZFCModel.{0}) : StepCode V (DistinctStep V) := by
  intro a i f z
  unfold DistinctStep
  sets16410

def Plentiful (V : ZFCModel.{0}) (C D p Y : V.obj) :=
  ∀ H K, V.mem H C → V.sub K Y → V.AtMost K V.omegaOne →
    ∃ z, V.mem z H ∧ V.mem z D ∧ ¬V.mem (V.app p z) K

theorem distinct_history (ma : V.Map a V.omegaTwo C)
    (mp : V.Map p X Y) (sub : V.sub D X) (pl : Plentiful V C D p Y) :
    ∃ f, History V (DistinctStep V) (push a (push D (V.env p))) V.omegaTwo f := by
  apply dependent_history (distinct_step_code V) V.laws.omegaTwo_spec.1.1
  intro i mi f hist
  obtain ⟨r,mf⟩ := hist.1
  have ok (j) (mj : V.mem j i) : V.mem (V.app f j) X := by
    obtain ⟨u,z,_,t,_,_,_,_,m,_⟩ := hist.2 _ mj
    rw [map_at mf t]
    exact sub _ m
  obtain ⟨s,rs⟩ := V.relate i Y (push f (V.env p))
    (fun e => ∃ z, V.atPair (e 2) (e 0) z ∧ V.atPair (e 3) z (e 1)) (by sets16410)
  obtain ⟨g,mg,ev⟩ := select rs (fun j m => ⟨_,(mp.2 _ (ok _ m)).1,_,(mf.2 _ m).2,
    (mp.2 _ (ok _ m)).2⟩)
  obtain ⟨K,b⟩ := V.cut Y (push i (V.env g))
    (fun e => ∃ j, V.mem j (e 1) ∧ V.atPair (e 2) j (e 0)) (by sets16410)
  have one := next_inf (V:=V) ⟨V.omega_card,.inl rfl⟩ V.laws.omegaOne_spec
  have sm : V.AtMost K V.omegaOne := by
    apply image_small mg (below_next V.laws.omegaTwo_spec one mi)
    intro y my
    obtain ⟨_,j,m,t⟩ := (b _).mp my
    exact ⟨_,m,map_at mg t⟩
  obtain ⟨z,mz,dz,nz⟩ := pl _ _ (ma.2 _ mi).1 (fun _ m => ((b _).mp m).1) sm
  have t := mp.2 z (sub _ dz)
  refine ⟨z,_,_,(ma.2 _ mi).2,mz,dz,t.2,?_⟩
  intro j w mj jw x
  obtain ⟨y,jy,k⟩ := ev _ mj
  have e : y = w := (map_at mf jy).symm.trans (map_at mf jw)
  subst y
  have u := (map_at mp k).symm.trans (map_at mp x)
  exact nz ((b _).mpr ⟨t.1,j,mj,u ▸ (mg.2 _ mj).2⟩)

end
end IU11121.Spectra.FreshRows
