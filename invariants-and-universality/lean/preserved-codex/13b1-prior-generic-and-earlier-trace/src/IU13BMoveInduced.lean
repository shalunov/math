import IU13BMoveSandwich

namespace IU13B1.Motion
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Reflection IU16410.CohenRealization
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective IU16410.ZFCModel.Columns13B1
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.Rise
open IU13B2.Dyadic.InternalTree.Construction IU11121.Forcing IU11121.Extension
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K S a b f j k χ x y z : V.obj}
variable {E F R L P D Q p q r d t u v n l T : V.obj}
variable {G : Set V.obj} {φ ψ : Formula}
set_option maxHeartbeats 4000000

open IU13B1.TraceName IU13B2.Dyadic.FirstTrace
variable {J I E' : V.obj} {Z : Set V.obj}



open InternalTree.SyntaxAll IU13B1.Tail IU13B.ModelBT.Wadge.Projective.Short

open IU13B1.Sparse IU13B2.Dyadic.Fragment
variable {s W N O Z₀ F₀ : V.obj} {l₀ : List Formula}

open IU13B2.Dyadic.InternalTree.Reading IU13B2.Dyadic.StemCode
variable {π τ μ ν ρ σ : V.obj} {Ω Ω' : IU11121.Forcing.Order V.toSets}
variable {M : Presentation Ω} {B₀ : Presentation Ω'} {G₀ : Set V.obj}

variable {R₁ S₁ D₁ K₁ T₁ A₁ U₁ H₁ f₁ b₁ π₁ s₁ r₁ v₁ X₁ Y₁ Z₁ : V.obj}
variable {l₁ : List Formula}

variable {A₀ : Stock V} {w m h i c e C' a' p' q' : V.obj} {yes : Bool} {θ : Formula}

variable (o : Desk A₀ T X P Q S)
variable (m₀ : Frame A₀ P Q C' E)


def View (V : ZFCModel.{0}) (C' : V.obj) (G : Set V.obj) : Set V.obj :=
  {p | V.mem p C' ∧ p ∈ G}

include o m₀

theorem directed (g : Generic (tripleOrder A₀) G)
    (i : p ∈ View V C' G) (j : q ∈ View V C' G) :
    ∃ r ∈ View V C' G, V.atPair E r p ∧ V.atPair E r q := by
  obtain ⟨a,s,J,_,_,i₀,rfl⟩ := m₀.split i.1
  obtain ⟨b,t,K,_,_,j₀,rfl⟩ := m₀.split j.1
  obtain ⟨z,c,l,k⟩ := g.directed _ i.2 _ j.2
  obtain ⟨r,u,H,_,v,_,rfl⟩ := split_triple A₀ (g.valid _ c)
  rcases common_prefix A₀ ((triple_iff _ _ _ _).mp i₀).2.1
      ((triple_iff _ _ _ _).mp j₀).2.1 v (open_step l).2.1 (open_step k).2.1 with w₀|w₀
  · obtain ⟨_,a₁,b₁,e⟩ := close_pair o m₀ i.1 j.1 l k w₀
    exact ⟨_,⟨a₁,g.weaker _ c _ b₁⟩,e⟩
  obtain ⟨_,a₁,b₁,e⟩ := close_pair o m₀ j.1 i.1 k l w₀
  exact ⟨_,⟨a₁,g.weaker _ c _ b₁⟩,e.symm⟩

theorem trace (g : Generic (tripleOrder A₀) G) (z : FilterOver V T P F)
    (h : V.ordered (V.sUnion F) b ∈ G) (cp : V.mem C' T) (ep : V.mem E T) :
    Induced V T C' E (View V C' G) := by
  refine ⟨fun _ l => l.1,fun _ l _ y => ⟨((m₀.edge _ _).mp y).2.1,
    g.weaker _ l.2 _ (m₀.step y)⟩,fun _ l _ y => directed o m₀ g l y,?_⟩
  intro X' x'
  obtain ⟨D,n',r'⟩ := o.cuts.asks cp ep x'
  have d' : DenseOn V C' E D := by
    refine ⟨fun _ e₁ => ((r' _).mp e₁).1,?_⟩
    intro p h₁
    by_cases k : ∀ u, V.atPair E u p → ¬V.mem u X'
    · exact ⟨_,(r' _).mpr ⟨h₁,.inr k⟩,(m₀.edge _ _).mpr
        ⟨h₁,h₁,(tripleOrder A₀).refl _ ((m₀.points _).mp h₁).1⟩⟩
    push Not at k
    obtain ⟨q,u,v⟩ := k
    exact ⟨_,(r' _).mpr ⟨((m₀.edge _ _).mp u).1,.inl v⟩,u⟩
  obtain ⟨p,m',u⟩ := old_dense o m₀ g z h n' d'
  exact ⟨p,⟨d'.1 _ u,m'⟩,((r' _).mp u).2⟩

end IU13B1.Motion
