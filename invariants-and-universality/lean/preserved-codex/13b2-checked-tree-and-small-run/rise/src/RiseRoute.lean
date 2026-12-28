import RiseGuarded
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Rise
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K T S a b c f g i j k χ x y z : V.obj}
variable {E F R L P N D₀ Q p q r d s t u v w n m l : V.obj}
variable {W : Stock V} {J B₀ Z : V.obj}
variable {α β γ δ ε ζ η θ ι κ μ ν ξ ο ρ σ τ φ ψ : V.obj}
open IU11121.Forcing IU11121.Extension FirstTrace StemCode
variable {O : IU11121.Forcing.Order V.toSets} {G : Set V.obj}

open SyntaxAll Fragment
variable {φ₀ ψ₀ θ₀ : Formula} {Ω o : V.obj}

open Cross IU11121.Forcing.Syntax
open Construction
variable {D' : V.obj}
variable {D D₁ J₁ β₀ β₁ B₁ p₁ p₂ q₁ q₂ b₁ b₂ x₁ x₂ y₁ y₂ : V.obj}
variable {h : V.obj}


theorem itinerary_link (it : Iteration V P L T D₀) (t : Trail V P L A J w f g h B)
    (m₀ : V.mem m V.omega) (n₀ : V.mem n V.omega) (l : V.sub m n) :
    Handoff V L (V.app f m) (V.app g m) (V.app h m) (V.app f n) (V.app g n) (V.app h n) := by
  rcases V.omega_ord.2.2 _ _ m₀ n₀ with rfl|u|u
  · obtain ⟨_,_,_,c,j,e⟩ := t.tile _ m₀
    obtain ⟨a,b⟩ := (c _).mp j.1
    refine ⟨refl _,earlier_prefix it a b,?_⟩
    intro x y k
    have d := e.1 _ _ k
    exact ⟨_,_,k,it.orderOn.refl _ ((c _).mp d.1).1,it.orderOn.refl _ d.2.2.1⟩
  · exact along it t n₀ u
  exact (not_self (l _ u)).elim

theorem route (it : Iteration V P L T D₀) (t : Trail V P L A J w f g h B) :
    Chain V P L f g := by
  refine ⟨t.times,t.rows,fun _ _ i j l => (itinerary_link it t i j l).1,?_,?_,?_⟩
  · intro i j u v l
    exact (it.projections.restrict _ (t.times.2 _ u).1 _ _ (t.rows.2 _ v).1
      (itinerary_link it t u v l).2.1).2.1
  · intro i j u v l x y e
    rw [restrict_pair (itinerary_link it t u v l).2.1]
    exact ⟨fun k => k.1,fun k => ⟨k,e⟩⟩
  intro i x u k
  obtain ⟨_,_,_,c,j,_⟩ := t.tile _ u
  exact ⟨_,u,((c _).mp j.1).2 _ k⟩

theorem join_route (it : Iteration V P L T D₀) (o : V.Ordinal J) (j : Cut V P J R)
    (t : Trail V P L A J w f g h B) :
    ∃ q, V.mem q R ∧ Threaded V f g q ∧
      ∀ i, V.mem i V.omega → Bank13B2.Prefix V q (V.app f i) (V.app g i) ∧
        V.atPair L q (V.app g i) := by
  have u := route it t
  obtain ⟨q,m,b,k,_⟩ := fusion it u
  refine ⟨_,(j _).mpr ⟨m,?_⟩,b,?_⟩
  · rintro x ⟨v,e⟩
    obtain ⟨i,l,d,_⟩ := (thread_at b).mp e
    exact o.1 _ (t.tile _ l).1 _ d
  intro i l
  obtain ⟨_,_,_,c,a,_⟩ := t.tile _ l
  exact ⟨(k _ l _).mpr (earlier_prefix it (t.rows.2 _ l).1 ((c _).mp a.1).2),thread_desc it u b l⟩

end IU13B2.Dyadic.InternalTree.Rise
