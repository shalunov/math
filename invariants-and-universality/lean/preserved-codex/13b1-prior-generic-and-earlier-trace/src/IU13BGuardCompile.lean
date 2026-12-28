import IU13BGuardAnchor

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
variable {Z : M.obj}
variable {u' t₀ f' U' T' E' C' K' Q' a' b₀' l' : M.obj} {G' : Set M.obj}

def Compiled (M : ZFCModel.{0}) (φ ψ : Formula) :=
  (∀ s, φ.holds M.mem s → (∃ D, Anchor M (s 6) (s 5) D (s 0) (s 4) (s 3) (s 9)) →
    ψ.holds M.mem s) ∧
  ∀ yes w x y T C E u K f U b t, Decoded M yes ψ w x y T C E u K f U b t →
    Decoded M yes φ w x y T C E u K f U b t ∧
      ∃ D, M.mem D T ∧ Anchor M C E D b u K w

theorem compile (M : ZFCModel.{0}) (φ : Formula) : ∃ ψ, Compiled M φ ψ := by
  obtain ⟨θ,t,l⟩ := upAnchor M 7 6 0 1 5 4 10
  refine ⟨both φ (ex θ),?_,?_⟩
  · rintro s a ⟨D,h⟩
    exact (holds_both _ _ _ _).mpr ⟨a,(holds_ex _ _ _).mpr ⟨D,(t (push D s)).mpr h⟩⟩
  intro yes w x y T C E u K f U b t₀ d
  obtain ⟨tr,n,o,i,j,k,c,e,h,v,m,u₀,z,p,s,g,t'⟩ := d
  have ins : Inside M T (data M C E u K f U b x y w) := by
    rintro (_|_|_|_|_|_|_|_|_|_)
    · exact z
    · exact u₀
    · exact m
    · exact v
    · exact h
    · exact e
    · exact c
    · exact i
    · exact j
    exact k
  obtain ⟨h₁,h₂⟩ := (sat_both _ _ _ _ _).mp s
  obtain ⟨D,hD,a⟩ := (sat_ex _ _ _ _).mp h₂
  exact ⟨⟨tr,n,o,i,j,k,c,e,h,v,m,u₀,z,p,h₁,g,t'⟩,D,hD,l _ tr _ (extend ins hD) a⟩

theorem Compiled.obtain_trace (c : Compiled M φ ψ)
    (grid : Grid M π) (h : Key M π v X Y d r n w) (hd : real M d)
    (z : Decoded M yes ψ w x y T C E u K f U b t) :
    Decoded M yes φ w x y T C E u K f U b t ∧
      ∃ A l, M.Map l M.omega A ∧ Traced M T C E b u K π v X Y d r l ∧
        ∀ (N : ZFCModel.{0}) (ι : Inclusion M N) I G, Induced M T C E G → Visible ι I G →
          t ∈ G → n ∈ Stream M l G := by
  obtain ⟨de,D,hD,_,_,_,k,a,p,q⟩ := c.2 _ _ _ _ _ _ _ _ _ _ _ _ _ z
  obtain ⟨_,v',hc⟩ := h
  obtain rfl := only k
  obtain ⟨rfl,rfl⟩ := v'.unique a
  obtain ⟨tr,_,_,_,_,_,_,_,_,_,_,_,_,_,_,o',_⟩ := id z
  obtain ⟨A,l,m,y₀⟩ := q.trace hc grid hd o' (tr _ hD)
  refine ⟨de,A,l,m,y₀,?_⟩
  intro N ι I G j e ht
  have k := ((y₀.1 N ι I G j e ⟨_,ht⟩).1.member n).mp
  exact k (p.at_trace (j.localize o' (tr _ hD)) e ht (z.value j e ht).1)

end IU13B1.Guard
