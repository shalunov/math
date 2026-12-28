import IU13BBoundSigns

namespace IU13B1.Decode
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

open IU13B1.Guard IU13B1.Bound
variable {ξ : Formula}


def Shape (M : ZFCModel.{0}) (o h : M.obj) :=
  ∀ z, M.mem z h → ∃ p i j k, M.mem i o ∧ M.mem j o ∧ M.mem k o ∧
    p = M.ordered i j ∧ z = M.ordered p k

def Address (M : ZFCModel.{0}) (o w h : M.obj) :=
  Shape M o h ∧ ∃ z u R, z = M.empty ∧ Spin M z u ∧ Chart M w R ∧
    ∀ n p, M.atPair u n p → M.mem n o → ∀ k, M.mem k o →
      (M.atPair h p k → M.atPair R n k) ∧ (M.atPair R n k → M.atPair h p k)

theorem address (a : Pairing M h) :
    ∃ w, real M w ∧ Address M M.omega w h := by
  obtain ⟨P,k,m,_⟩ := a
  obtain ⟨u,l,r⟩ := spin M
  obtain ⟨R,t⟩ := M.relate M.omega M.omega (push u (M.env h))
    (fun s => ∃ p, M.atPair (s 2) (s 0) p ∧ M.atPair (s 3) p (s 1)) (by int16410)
  change M.Rel M.omega M.omega R (fun x y => ∃ p, M.atPair u x p ∧ M.atPair h p y) at t
  obtain ⟨w,i,z⟩ := word M R
  refine ⟨w,i,?_,M.empty,u,R,rfl,l,z,?_⟩
  · intro z hz
    obtain ⟨p,hp,e⟩ := m.1 _ hz
    obtain ⟨i,j,x,y,f⟩ := (k _).mp hp
    exact ⟨p,i,j,_,x,y,(m.2 _ hp).1,f,e⟩
  intro n p up hn k hk
  refine ⟨fun i => (t.2 _ _ hn hk).mpr ⟨_,up,i⟩,?_⟩
  intro i
  obtain ⟨q,g,l⟩ := (t.2 _ _ hn hk).mp i
  exact r _ _ _ g up ▸ l

theorem Address.sub (a : Address M M.omega w h) (b : Address M M.omega w k) : M.sub h k := by
  obtain ⟨s,_,u,R,rfl,t,c,e⟩ := a
  obtain ⟨_,_,v,S,rfl,y,d,f⟩ := b
  intro z hz
  obtain ⟨p,i,j,l,hi,hj,hl,rfl,rfl⟩ := s _ hz
  obtain ⟨n,m,⟨_,rfl,i'⟩,⟨_,rfl,j'⟩⟩ := Digit.cover t y hi hj
  exact (f _ _ j' m _ hl).2 ((coincide c d m hl).mp ((e _ _ i' m _ hl).1 hz))

theorem Address.eq (a : Address M M.omega w h) (b : Address M M.omega w k) : h = k :=
  M.laws.ext _ _ fun _ => ⟨a.sub b _,b.sub a _⟩

end IU13B1.Decode
