import IU13BDigitFixed

namespace IU13B1.Digit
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

def Chosen (L : Presentation P) (b t π v w : M.obj) :=
  Grid M π ∧ real M w ∧ Original M π v w ∧ Standards L π v b t ∧
    Twice M L.carrier L.edges (M.power L.carrier) b t w

theorem choose [Countable M.obj] (L : Presentation P)
    (d₀ : TestData L S L₀ a Q R A f U τ p q t K b B l₀ params) :
    ∃ π v w, Chosen L b t π v w := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,d,π,_,_,v,_,_,_,s,_,_,res⟩ := d₀
  obtain ⟨_,_,_,scan⟩ := res.2.2
  obtain ⟨w,h,e,k⟩ := build L s.read.domain s.read.grid (b := b) (t := t) (v := v)
    (fun g => ⟨(scan g).1,(scan g).2.2⟩)
  exact ⟨π,v,w,s.read.grid,h,e,fun g =>
    computes (N := extension L g) (ι := checkInclusion L g) (t' := g.name t) (d := d) (π := π) (v := v) (b' := g.name b) (scan g).1 (scan g).2.2,k⟩

theorem Chosen.expand (h : Chosen L b t π v w) (φ : Formula) :
    ∃ ψ, Program M φ ψ ∧ ∀ K f U x y,
      φ.holds M.mem (data M L.carrier L.edges t K f U b x y w) →
        ψ.holds M.mem (data M L.carrier L.edges t K f U b x y w) := by
  obtain ⟨ψ,j⟩ := program M φ
  exact ⟨ψ,j,fun _ _ _ _ _ m => j.1 _ m ⟨_,h.2.2.2.2⟩⟩

theorem Chosen.recover (h : Chosen L b t π v w) (c : Program M φ ψ)
    (z : Decoded M yes ψ w x y T C E r K f U a p) :
    Decoded M yes φ w x y T C E r K f U a p ∧
      ∃ A d, M.Map d M.omega A ∧ Readback M T C E a r π v d :=
  c.decoded h.1 h.2.2.1 z

end IU13B1.Digit
