import RelayRunData
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Loom
open IU11121.Forcing IU11121.Extension FirstTrace StemCode Cross Construction Reading Rise
variable {V E : ZFCModel.{0}} {X Y U A B H K T S a b c f g i j k x y z : V.obj}
variable {F R L P N D Q p q r d s t u v w n m l π τ : V.obj}
variable {W : Stock V} {e : Inclusion V E} {G : Set V.obj}

open SyntaxAll Fragment IU11121.Forcing.Syntax
variable {φ ψ : Formula} {D₀ J Z : V.obj} {I : Set V.obj}
variable {O : IU11121.Forcing.Order V.toSets}
variable {R₀ Q₀ N₀ Y₀ U₀ S₀ : V.obj}
variable {s₀ : Cross.Stage V P L T D₀ Q₀ R₀ V.empty}
variable {B₀ F₀ C₀ : V.obj} {β : Prop}
variable {L' K' U' : V.obj}
variable {α β₀ δ ρ Ω : V.obj}
variable {η μ ν ξ γ γ' a₀ b₀ p₀ q₀ u₀ v₀ f₀ g₀ X₁ Y₁ A₁ L₁ K₁ : V.obj}
variable {H₀ : Frame V δ X Y A f L K π}
variable {F₁ : V.obj}
variable {W₀ : ZFCModel.{0}} {a₁ b₁ n₁ m₁ : V.obj}

variable {M : Presentation O} {χ : V.obj} {forms : List Formula} {r₀ : Nat → V.obj}
variable {G₀ : E.obj}
open IU11121.Forcing
open IU11121.Hull
variable {l : List Formula} {s₁ : Cross.Stage V P L T D₀ Q R a}

theorem station.get (s : station V P L A J f i b N F)
    (m : V.Map f A U) :
    ∃ Q X, Cut V P i Q ∧ Cut V P (V.app f i) X ∧ preparedAt V P L A i Q X b N F := by
  obtain ⟨_,_,_,_,_,e,c,t,p⟩ := s
  rw [map_at m e]
  exact ⟨_,_,c,t,p⟩

theorem Reindex.run_step [Countable V.obj] (w : Reindex V P L k χ H A U f D forms)
    (it : Iteration V P L T D₀) (o : V.Ordinal J) (sub : V.sub J V.omegaTwo)
    (z : spanBelow V P L A J f)
    (s : station V P L A J f i b N F) (u : V.mem d A) :
    ∃ j q K B, station V P L A J f j q K B ∧ through V P L f i b N F j q K B ∧
      onTime V P L J d j q B := by
  have i₀ := s.1
  have i₁ := s.2.1
  have m := w.pick.1.c.maps.1
  obtain ⟨Q,X,c,e,r⟩ := s.get m
  have a : ∃ j, V.mem j J ∧ V.mem j A ∧ V.sub i j ∧ (V.mem d J → V.sub d j) := by
    by_cases t : V.mem d J
    · rcases o.2.2 _ _ i₀ t with rfl|l|l
      · exact ⟨_,i₀,i₁,refl _,fun _ => refl _⟩
      · exact ⟨_,t,u,o.2.1 _ t _ l,fun _ => refl _⟩
      exact ⟨_,i₀,i₁,refl _,fun _ => o.2.1 _ i₀ _ l⟩
    exact ⟨_,i₀,i₁,refl _,fun h => (t h).elim⟩
  obtain ⟨j,j₀,j₁,l,h⟩ := a
  have g : ∃ C, DenseOn V P L C ∧ V.mem C A ∧ (DenseOn V P L d → d = C) := by
    by_cases k : DenseOn V P L d
    · exact ⟨d,k,u,fun _ => rfl⟩
    exact ⟨P,⟨refl _,fun _ y => ⟨_,y,it.orderOn.refl _ y⟩⟩,w.basic.2.1,fun v => (k v).elim⟩
  obtain ⟨C,t,x,v⟩ := g
  have y := (w.shorter i₁ (sub _ i₀)).2.2.1
  obtain ⟨B,r',u'⟩ := improve_agenda it w.basic (sub _ i₀) i₁ c x t y e r
  obtain ⟨R,r₁⟩ := cut_exists V P j
  obtain ⟨Y,s₁⟩ := cut_exists V P (V.app f j)
  obtain ⟨q,K,p',p₀,n'⟩ := z _ _ i₀ i₁ j₀ j₁ l _ _ _ _ _ _ (m.2 _ i₁).2
    (m.2 _ j₁).2 c e r₁ s₁ _ _ _ r'
  have k : necessary V P L q (improves V C L F B) := by
    intro a G g h
    have q₀ := ((s₁ _).mp p₀.1).1
    exact u' a _ g (g.weaker _ h _ ⟨q₀,((e _).mp r.1).1,(it.projections.restrict _ y _ _ q₀ p').2.1⟩)
  refine ⟨j,q,K,B,⟨j₀,j₁,_,_,_,(m.2 _ j₁).2,r₁,s₁,p₀⟩,
    ⟨l,_,_,(m.2 _ i₁).2,c,p',n',?_⟩,h,?_⟩
  · intro a G g h p hp
    have y := k a G g h _ hp
    exact ⟨t.1 _ y.1,y.2⟩
  intro a o' G g h p hp
  rw [v a]
  obtain ⟨_,z₀,_,_,un⟩ := (p₀.2.2.2 o' G g h).2.1
  refine ⟨(k _ _ g h _ hp).1,?_⟩
  intro q hq
  rw [un _ hp,un _ hq]
  exact it.orderOn.refl _ z₀

end IU13B2.Dyadic.InternalTree.Loom
