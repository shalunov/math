import IU11121RowsRandomNew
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

variable {book' : ScaleBook it} {gi : Generic it.order G₀}

variable {D' Y' F' y' r' S' : W.obj}

def RandomPlan (V : ZFCModel.{0}) (p r k f S h E : V.obj) :=
  SpareMap V h ∧ RootPatch V S h k r E ∧ AlwaysLive V V.omega (V.app f V.empty) p S ∧
    ∀ i, V.mem i V.omega → V.app h i = V.app (V.app f V.empty) (V.ordered i V.empty)

theorem zero_probe (std : StandardApp V) (sq : V.Product V.omega V.omega J)
    (mf : V.Map f J V.omega) (inj : V.InjOn f J) :
    ∃ h, SpareMap V h ∧ ∀ i, V.mem i V.omega → V.app h i = V.app f (V.ordered i V.empty) := by
  obtain ⟨a,ma,ia,ea⟩ := axis_map std sq V.laws.infinity.1.1
  obtain ⟨b,mb,ib,eb⟩ := axis_map std sq (V.laws.infinity.1.2 _ V.laws.infinity.1.1)
  obtain ⟨h,mh,eh⟩ := IU11122.compose_internal ma mf
  obtain ⟨t,mt,et⟩ := IU11122.compose_internal mb mf
  have dis (i j) (mi : V.mem i V.omega) (mj : V.mem j V.omega)
      (e : V.app h i = V.app t j) : False := by
    rw [eh _ mi,et _ mj] at e
    have eq := inj _ _ (ma.2 _ mi).1 (mb.2 _ mj).1 e
    rw [ea _ mi,eb _ mj] at eq
    exact one_ne V.laws (ordered_inj (M:=V) eq).2.symm
  refine ⟨h,⟨mh,?_,t,mt,?_,dis⟩,fun _ m => (eh _ m).trans (congrArg (V.app f) (ea _ m))⟩
  · intro i j mi mj eq
    rw [eh _ mi,eh _ mj] at eq
    exact ia _ _ mi mj (inj _ _ (ma.2 _ mi).1 (ma.2 _ mj).1 eq)
  intro i j mi mj eq
  rw [et _ mi,et _ mj] at eq
  exact ib _ _ mi mj (inj _ _ (mb.2 _ mi).1 (mb.2 _ mj).1 eq)

theorem random_plan (std : StandardApp V) (sc : Scale V.toSets Φ N)
    (tr : InternalTree.Tree V.toSets .random Φ N p T r)
    (mass : InternalTree.Positive V.toSets .random N p T r)
    (sq : V.Product V.omega V.omega J) (law : Data V V.omega Y b c g μ)
    (mf : V.Map (V.app f V.empty) J V.omega) (inj : V.InjOn (V.app f V.empty) J) :
    ∃ k S h E, Node V.toSets .random N r k ∧ IU11121.Positive V.toSets b μ S ∧
      RandomPlan V p r k f S h E := by
  obtain ⟨k,nr⟩ := labelled tr tr.2.1
  obtain ⟨h,sp,ev⟩ := zero_probe std sq mf inj
  obtain ⟨H,pos,live⟩ := live_projection std sc tr mass sq law mf inj
  obtain ⟨S,E,ps,sub,patch⟩ := root_patch std law pos sp nr.1 r
  refine ⟨k,S,h,E,nr,ps,sp,patch,?_,ev⟩
  intro W ι bc z near mz
  refine live bc z ?_ mz
  intro K fin
  obtain ⟨x,m,e⟩ := near _ fin
  exact ⟨x,(bc.sub _ _).mpr sub _ m,e⟩

end
end IU11121.Spectra.FreshRows
