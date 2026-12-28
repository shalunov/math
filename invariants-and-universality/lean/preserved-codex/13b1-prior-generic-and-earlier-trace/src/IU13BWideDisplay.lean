import IU13BWidePass

namespace IU13B1.Wide
open IU16410 IU16410.ZFCModel IU16410.CohenRealization IU11121.Forcing IU11121.Extension
open IU16410.CohenRealization.BinaryNames (Row dRow raw_name_minimal RawNameDescends)
open IU13B2.Dyadic IU13B2.Dyadic.Fragment IU13B2.Dyadic.InternalTree.Rise
open IU13B.ModelBT.Wadge.Projective IU13B.ModelBT.Wadge.Projective.Short
open IU13B.ModelBT.Wadge.Projective.Short.Certificate
open IU13B1.Sparse IU16410.ZFCModel.Bank13B2
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective.Candidate
open IU11121.Forcing.Syntax
variable {M : ZFCModel.{0}} {P : IU11121.Forcing.Order M.toSets}
  {A B C D E F H K R S T U W X Y a b c d e f h i j k m n p q r s t u v w x y z : M.obj}
set_option maxHeartbeats 4000000
variable {N : ZFCModel.{0}} {ι : Inclusion M N} {G : Set M.obj} {I : N.obj}
open IU13B2.Dyadic.InternalTree.Reading IU13B2.Dyadic.StemCode
variable {π τ μ ν ρ σ l g o z₀ : M.obj}
open IU13B1.Motion IU13B1.Supports IU13B1.TraceName
variable {L : Presentation P} {a₀ e₀ p₀ z₁ u₀ v₀ x₀ b₀ : M.obj} {yes : Bool} {θ : Formula}
open IU13B2.Dyadic.Cross IU13B2.Dyadic.InternalTree
variable {b' t' : N.obj}
variable {Q c₀ S₀ L₀ D₀ Q₀ H₀ F₀ P₀ K₀ A₀ : M.obj} {φ ψ : Formula}
variable {l₀ : List Formula} {params : List M.obj}
open InternalTree.SyntaxAll IU13B1.Tail
variable {J P₁ L₁ T₁ D₁ : M.obj}
open IU13B1.Digit IU13B2.Dyadic.InternalTree.Construction
variable {u₁ u₂ u₃ u₄ u₅ u₆ w₁ w₂ w₃ π₁ v₁ v₂ v₃ a₁ d₁ d₂ e₁ e₂ j₁ j₂ b₁ b₂ : M.obj}
variable {Z : M.obj}
variable {u' t₀ f' U' T' E' C' K' Q' a' b₀' l' : M.obj} {G' : Set M.obj}

open IU13B1.Guard IU13B1.Decode
variable {ξ ζ : Formula}


theorem display (L : Presentation P) (g₀ : Grid M h) (dig : Digital L t K b τ p q) :
    ∃ l d r X Y v n, Display L l h d r X Y v n t K b := by
  obtain ⟨_,A,l,π,d,r,X,Y,v,n,m,u,hd,_,a⟩ := dig
  obtain ⟨r',_,r₀⟩ := alphabet g₀ π r
  obtain ⟨Y',_,y₀⟩ := alphabet g₀ π Y
  obtain ⟨v',_,v₀⟩ := alphabet g₀ π v
  obtain ⟨Z,hz⟩ := M.cut M.omega (M.env X) (fun s => M.mem (s 0) (s 1)) (by int16410)
  change ∀ i, M.mem i Z ↔ M.mem i M.omega ∧ M.mem i X at hz
  have c : CutMask M X Z := fun i e => (and_iff_right e).symm.trans (hz i).symm
  refine ⟨l,d,r',Z,Y',v',n,g₀,(M.laws.power_spec _ _).mpr (fun _ l => ((hz _).mp l).1),
    hd,u,⟨A,m⟩,?_⟩
  intro G g
  obtain ⟨tr,k,hb,z⟩ := a g
  refine ⟨tr,⟨hb,fun i e => (z i e).trans (v₀.scan e)⟩,?_⟩
  constructor
  · intro e
    obtain ⟨_,w,j⟩ := (k _).mp e
    exact ⟨(tr.member _).mp w,through c y₀ r₀ hd (tr.pass.mp j)⟩
  rintro ⟨e,y⟩
  apply (k _).mpr
  refine ⟨((extension L g).laws.power_spec _ _).mpr ?_,(tr.member _).mpr e,
    tr.pass.mpr (through (fun i z => (c i z).symm) y₀.rev r₀.rev hd y)⟩
  intro j hj
  obtain ⟨i,w,rfl⟩ := (tr.2 j).mp hj
  exact (Reading.digit (checkInclusion L g) _).mpr ⟨_,w.1,rfl⟩

end IU13B1.Wide
