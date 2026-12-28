import IU13BGuardRequest

namespace IU13B1.Guard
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

theorem on_stream (L : Presentation P) (g : Generic P G) (hp : p ∈ G)
    (m : M.Map l M.omega A) (hi : M.mem i M.omega) (k : On M L.edges l p i) :
    i ∈ Stream M l G := by
  obtain ⟨q,e,r⟩ := k
  exact ⟨hi,(map_at m e).symm ▸ g.weaker _ hp _ ((L.edge _ _).mp r)⟩

theorem gate [Countable M.obj] (L : Presentation P) (m : M.Map l M.omega A)
    (by₀ : Binary M π v Y) (br : Binary M π u r) (hd : real M d)
    (all : ∀ {G}, Generic P G → p ∈ G → Pass M π d u X v (Stream M l G)) :
    Gate M M.omega L.edges (M.power L.carrier) l X Y d r p := by
  refine ⟨need L (request (s := M.env p) (equalUp M 0 0) (fun _ _ => Iff.rfl)) m ?_,?_,?_⟩
  · intro G g hp
    obtain ⟨i,h⟩ := (all g hp).2.1
    exact ⟨i,h,rfl⟩
  · intro i hi
    apply need L (request (s := push r (M.env i)) (edge M 5 6 0).up (fun _ _ => Iff.rfl)) m
    intro G g hp
    obtain ⟨j,hj,k⟩ := (all g hp).2.2.2.2 _ hi
    exact ⟨j,hj,(br _ _ ((M.laws.power_spec _ _).mp hd _ hi) hj.1).mpr k⟩
  intro q eq i hi a
  have lq := (L.edge _ _).mp eq
  obtain ⟨G,g,h⟩ := generate P lq.1
  have pass₀ := all g (g.weaker _ h _ lq)
  refine ⟨(pass₀.1 _ (on_stream L g h m hi a)).2,?_⟩
  intro j hj
  constructor
  · intro x e
    apply need L (request (s := M.env j) (equalUp M 0 5) (fun _ _ => Iff.rfl)) m
    intro Z z hq
    have p₀ := all z (z.weaker _ hq _ lq)
    exact ⟨j,p₀.2.2.1 _ (on_stream L z hq m hi a) _ hj x ((by₀ _ _ hi hj).mp e),rfl⟩
  intro b
  apply need L (request (s := push Y (push i (M.env j)))
    ((edge M 5 0 6).up.both (edge M 5 0 7).up) (fun _ _ => Iff.rfl)) m
  intro Z z hq
  have p₀ := all z (z.weaker _ hq _ lq)
  obtain ⟨k,hk,a₁,a₂⟩ := p₀.2.2.2.1 _ (on_stream L z hq m hi a) _ (on_stream L z hq m hj b)
  exact ⟨k,hk,(by₀ _ _ hk.1 hi).mpr a₁,(by₀ _ _ hk.1 hj).mpr a₂⟩

end IU13B1.Guard
