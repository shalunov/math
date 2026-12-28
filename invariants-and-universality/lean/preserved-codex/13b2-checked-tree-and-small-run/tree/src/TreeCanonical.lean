import TreePoolLaw
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K T S a b c f g i j k χ x y z : V.obj}
variable {E F R L P N D₀ Q p q r d s t u v w n m l : V.obj}

variable {W : Stock V} {J B₀ : V.obj}
variable {α β γ δ ε ζ η θ ι κ μ ν ξ ο ρ σ τ φ ψ : V.obj}

open IU11121.Forcing IU11121.Extension IU11121.Forcing.Syntax
namespace SyntaxAll

variable {ψ : Formula}

theorem canonical (h : Chosen V ψ P E w b R) (k : Chosen V ψ P E w b N) : R = N := by
  obtain ⟨a,X,o,c,u,m⟩ := h
  obtain ⟨i,Y,r,d,v,l⟩ := k
  have e : a = i := by
    rcases V.ord_compare o r with s|t
    · rcases V.ord_compare r o with g|j
      · exact V.laws.ext _ _ fun x => ⟨g x,s x⟩
      · exact (m i j ⟨r,Y,v.1.choose,d,v.1.choose_spec⟩).elim
    exact (l a t ⟨o,X,u.1.choose,c,u.1.choose_spec⟩).elim
  subst i
  obtain rfl := V.laws.ext X Y fun x => (c _).trans (d x).symm
  exact V.laws.ext _ _ fun x => (u.2 _).trans (v.2 x).symm

theorem choose_name {O : IU11121.Forcing.Order V.toSets} (Z : Presentation O) (ψ : Formula) :
    ∃ N, Chosen V ψ Z.carrier Z.edges V.omega V.empty N := by
  let P := Z.carrier
  let E := Z.edges
  obtain ⟨N,_,i,j,w,b,d,_⟩ := package Z ψ ψ
  obtain ⟨a,o,h⟩ := stage_member_some_ordinal (ground_transitive_cover V) N
  obtain ⟨X,c,_⟩ := rank_stage_exists V a
  have init : Usable V ψ P E V.omega V.empty a :=
    ⟨o,X,_,c,(c _).mpr h,_,_,w,b,d⟩
  obtain ⟨A,q⟩ := V.cut (V.succ a) (push P (push E (push V.omega (V.env V.empty)))) _
    (dUsable V ψ 1 2 3 4 0)
  change ∀ i, V.mem i A ↔ V.mem i (V.succ a) ∧ Usable V ψ P E V.omega V.empty i at q
  have e := (q a).mpr ⟨(V.mem_succ _ _).mpr (.inr rfl),init⟩
  obtain ⟨t,m,u⟩ := V.laws.foundation _ (nonempty_set e)
  obtain ⟨r,l,Y,y,g,f,p⟩ := (q _).mp m
  obtain ⟨H,cH⟩ := V.cut Y (push P (push E (push V.omega (V.env V.empty)))) _
    (dSingle V ψ 1 2 3 4 0)
  change ∀ x, V.mem x H ↔ V.mem x Y ∧ Single V ψ P E V.omega V.empty x at cH
  refine ⟨V.sUnion H,t,Y,l,g,⟨⟨_,f,p⟩,?_⟩,?_⟩
  · intro z
    rw [V.laws.union_spec]
    exact exists_congr fun x => (and_congr (cH x) Iff.rfl).trans and_assoc
  intro x hx v
  apply u _ hx
  refine (q x).mpr ⟨(V.mem_succ _ _).mpr (.inl ?_),v⟩
  rcases (V.mem_succ _ _).mp r with e|rfl
  · exact o.1 _ e _ hx
  exact hx
end SyntaxAll

end IU13B2.Dyadic.InternalTree
