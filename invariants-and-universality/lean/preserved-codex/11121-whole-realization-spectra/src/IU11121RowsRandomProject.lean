import IU11121RowsRandomPlan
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

theorem RandomPlan.probe (plan : RandomPlan V p r k f S h E)
    (sc : Scale V.toSets Φ N) (tr : InternalTree.Tree V.toSets .random Φ N p T r)
    (nr : Node V.toSets .random N r k) (sq : V.Product V.omega V.omega J)
    (mf : V.Map f V.omega B) (rows : WalkingRows V J V.omega f)
    (co : Generic (InternalTree.order V.toSets .random Φ N) G₀)
    (bc : BaseChange V W ι) (mat : GenericMatrix V G₀ W ι F') (bs : BoardStream W F' x₁)
    (mp : p ∈ G₀) (pt : WindowPoint V W ι V.omega H H₁) (sub : V.sub H S)
    (rec' : Recorded W (ι J) (ι f) (ι p) H₁ F') :
    ProbeBits W (ι h) (ι E) H₁ x₁ := by
  obtain ⟨sp,patch,live,ev⟩ := plan
  obtain ⟨_,m⟩ := tr.1
  have near : Adherent W (ι V.omega) (ι S) H₁ := by
    intro K fin
    obtain ⟨z,mz,e⟩ := pt.near K fin
    exact ⟨_,(bc.sub _ _).mpr sub _ mz,e⟩
  obtain ⟨u,mu,row,hit⟩ := live.first mf rows m bc near pt.value rec'
  obtain ⟨_,mF⟩ := mat.1
  have z : V.mem V.empty V.one := (V.mem_succ _ _).mpr (Or.inr rfl)
  intro n mn
  obtain ⟨i,mi,rfl⟩ := bc.naturals mn
  rw [bc.app sp.1 mi,bc.mem,bs.2 _ mn]
  by_cases ik : V.mem i k
  · have mr := node_map sc nr
    have y : V.Map (V.app r i) V.one V.two := nr.2.2 _ ik
    have e := map_at mF (matrix_root sc co bc mat mp tr _
      ((bc.edge _ _ _).mpr (mr.2 _ ik).2))
    rw [e,← bc.empty,bc.app y z]
    exact patch.read sp nr pt sub ik
  have no := (patch.2 _ mi).1 ik
  refine iff_of_true ?_ no
  obtain ⟨s,ms,sf,y,sy⟩ := matrix_branch sc co bc mat mp tr i mi
  have e := map_at mF (sf _ ((bc.edge _ _ _).mpr sy))
  have my := (random_entry sc tr nr ms sy ik).1
  have d := map_at mu (random_bit sc tr nr ms sy ik bc sf hit)
  have v := row _ ((bc.mem _ _).mpr ((sq _).mpr ⟨_,_,mi,V.laws.infinity.1.1,rfl⟩))
  rw [bc.app (rows _ V.laws.infinity.1.1) ((sq _).mpr ⟨_,_,mi,V.laws.infinity.1.1,rfl⟩)] at v
  rw [ev _ mi,e,← bc.empty,bc.app my z]
  exact v.trans d

end
end IU11121.Spectra.FreshRows
