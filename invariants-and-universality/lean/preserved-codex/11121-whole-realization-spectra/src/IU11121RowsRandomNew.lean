import IU11121RowsRandomMismatch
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

def BoardStream (V : ZFCModel.{0}) (F x : V.obj) :=
  V.Map x V.omega V.two ∧
    ∀ i, V.mem i V.omega → V.app x i = V.app (V.app F i) V.empty

theorem BoardStream.unique (p : BoardStream V F x) (q : BoardStream V F y) : x = y :=
  V.map_ext p.1 q.1 (fun _ m => (p.2 _ m).trans (q.2 _ m).symm)

theorem GenericMatrix.stream (st : StandardApp W) (sc : Scale V.toSets Φ N)
    (co : Generic (InternalTree.order V.toSets .random Φ N) G₀)
    (bc : BaseChange V W ι) (mat : GenericMatrix V G₀ W ι F') :
    ∃ x, BoardStream W F' x := by
  obtain ⟨r,hr⟩ := W.relate W.omega W.two (W.env F')
    (fun e => e 1 = W.app (W.app (e 2) (e 0)) W.empty) (by solveTree11121 st)
  apply select hr
  intro j mj
  obtain ⟨i,mi,rfl⟩ := bc.naturals mj
  obtain ⟨p,mp,w,root,eq⟩ := mat.2 i mi
  obtain ⟨T,r,tree,_,_⟩ := co.valid p mp
  have mw : V.Map w V.one V.two := (root_coordinate sc co mp tree mp root).1
  have e : V.mem V.empty V.one := (V.mem_succ _ _).mpr (Or.inr rfl)
  refine ⟨W.app (W.app F' (ι i)) W.empty,?_,rfl⟩
  rw [eq,← bc.empty,bc.app mw e,← bc.two,bc.mem]
  exact (mw.2 _ e).1

theorem GenericMatrix.fresh (std : StandardApp V) (sc : Scale V.toSets Φ N)
    (co : Generic (InternalTree.order V.toSets .random Φ N) G₀)
    (bc : BaseChange V W ι) (mat : GenericMatrix V G₀ W ι F') (bs : BoardStream W F' x₁) :
    ¬ ∃ x, ι x = x₁ := by
  rintro ⟨x,rfl⟩
  have mx : V.Map x V.omega V.two := by
    apply bc.down_map
    rw [bc.omega,bc.two]
    exact bs.1
  obtain ⟨P⟩ := tree_code std .random Φ N
  obtain ⟨B,cut⟩ := V.cut P.carrier (V.env x)
    (fun z => ∃ i w, V.mem i V.omega ∧ RootValue V (z 0) i w ∧
      ¬ V.app w V.empty = V.app (z 1) i)
    (by unfold RootValue LeastNode;solveTree11121 std)
  obtain ⟨q,mq,hit⟩ := co.meets (d:=B) (by
    intro p cp
    obtain ⟨q,cq,rq,k⟩ := random_mismatch std sc cp mx
    exact ⟨q,(cut _).mpr ⟨(P.valid _).mpr cq,k⟩,cq,cp,rq⟩)
  obtain ⟨i,w,mi,rv,no⟩ := ((cut _).mp hit).2
  change V.app w V.empty ≠ V.app x i at no
  obtain ⟨T,r,tr,_,_⟩ := co.valid _ mq
  have root := matrix_root sc co bc mat mq tr
  obtain ⟨_,mF⟩ := mat.1
  have e := map_at mF (root _ ((bc.edge _ _ _).mpr ((root_value tr).mp rv)))
  have mw : V.Map w V.one V.two := (root_coordinate sc co mq tr mq rv).1
  have k : V.mem V.empty V.one := (V.mem_succ _ _).mpr (Or.inr rfl)
  have d := bs.2 _ ((bc.nat _).mpr mi)
  rw [bc.app mx mi,e,← bc.empty,bc.app mw k] at d
  exact no (bc.inject d.symm)

end
end IU11121.Spectra.FreshRows
