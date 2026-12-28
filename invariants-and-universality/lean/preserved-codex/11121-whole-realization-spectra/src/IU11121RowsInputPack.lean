import IU11121RowsTwinPack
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

theorem FibreSet.down (bc : BaseChange V W ι) (f : FibreSet W (ι p) (ι i) A₁) :
    ∃ a, ι a = A₁ := by
  obtain ⟨T,tr,mp⟩ := ground_transitive_cover V p
  obtain ⟨a,r⟩ := V.cut T (push p (V.env i))
    (fun z => V.atPair (z 1) (z 2) (z 0)) (by sets16410)
  have fa : FibreSet V p i a := by
    intro x
    rw [r]
    exact ⟨fun e => ⟨(parts_in_hull tr (tr _ mp _ e)).2,e⟩,And.right⟩
  exact ⟨a,(fa.lift bc).unique f⟩

def ArgCode (V : ZFCModel.{0}) (f y h E t u : V.obj) :=
  ∃ A B C, Marks V f y C ∧ Twin V C A B ∧ Twin V A h E ∧ Twin V B t u

theorem ArgCode.rigid (h₁ : ArgCode V f y h E t u) (h₂ : ArgCode V f y i F v w) :
    h = i ∧ E = F ∧ t = v ∧ u = w := by
  obtain ⟨A,B,C,mc,p,a,b⟩ := h₁
  obtain ⟨A',B',C',mc',p',a',b'⟩ := h₂
  obtain rfl : C = C' := V.laws.ext _ _ fun x => (mc _).symm.trans (mc' _)
  obtain rfl := p.1.unique p'.1
  obtain rfl := p.2.unique p'.2
  exact ⟨a.1.unique a'.1,a.2.unique a'.2,b.1.unique b'.1,b.2.unique b'.2⟩

theorem ArgCode.lift (ar : ArgCode V f y h E t u)
    (bc : BaseChange V W ι) : ArgCode W (ι f) (ι y) (ι h) (ι E) (ι t) (ι u) := by
  obtain ⟨_,_,_,m,p,a,b⟩ := ar
  exact ⟨_,_,_,m.lift bc,p.lift bc,a.lift bc,b.lift bc⟩

theorem omega_graph (pr : V.Product V.omega V.omega K)
    (mf : V.Map f V.omega V.omega) : V.sub f K := by
  intro z mz
  obtain ⟨n,mn,rfl⟩ := mf.1 _ mz
  exact (pr _).mpr ⟨_,_,mn,(mf.2 _ mn).1,rfl⟩

end
end IU11121.Spectra.FreshRows
