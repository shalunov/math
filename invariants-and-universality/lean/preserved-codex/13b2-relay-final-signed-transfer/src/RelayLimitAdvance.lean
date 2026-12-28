import RelayRunGeneric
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

theorem Reindex.limit_advance [Countable V.obj]
    (w : Reindex V P L k χ H A U f D forms) (sys : System V P L T D₀ φ ψ)
    (req : ∀ θ ∈ priorRequests, θ ∈ forms)
    (o : V.Ordinal J) (sub : V.sub J V.omegaTwo) (j₀ : V.mem J V.omegaTwo ∨ J = V.omegaTwo)
    (a₀ : V.mem J A) (lim : NoLast V J)
    (span : spanBelow V P L A J f) (i₀ : V.mem i J) (i₁ : V.mem i A) :
    advance V P L A f i J := by
  intro u v Q X R Y l m d x cut c b N F r
  have fm := w.pick.1.c.maps.1
  obtain rfl := map_at fm l
  obtain rfl := map_at fm m
  obtain ⟨π,t,on'⟩ := w.basic.2.2.2.2.2.2.2.2.2
  have s : station V P L A J f i b N F := ⟨i₀,i₁,_,_,_,l,d,x,r⟩
  obtain ⟨g,p,n⟩ := route_exists w sys.iter o sub span t s
  obtain ⟨q,y,h⟩ := p.fuse w sys.iter sub o a₀ c
  obtain ⟨Z,z⟩ := p.index
  obtain ⟨K,k₀⟩ := prior_graph V A R Y L Z
  have a := V.laws.infinity.1.1
  have z₀ := (z _ _).mpr ⟨_,_,_,a,n⟩
  suffices j : ∀ G, Generic (internalOrder sys.iter.orderOn) G → q ∈ G →
      current V P L A J R K F G ∧ agrees V Q N K G by
    exact ⟨q,K,(h _ _ _ _ _ a n).2,⟨y,k₀.1,(s.read_subset w o a₀ c).2,
      fun _ _ g v => (j _ g v).1⟩,fun _ _ g v => (j _ g v).2⟩
  intro G e q'
  obtain ⟨k,l',v⟩ := w.limit_rows sys req o sub j₀ a₀ lim cut c p on' z h k₀ e q'
  have hit := p.passes_of h sys.iter.orderOn e q'
  have ag := s.active _ G e (hit _ _ _ _ _ a n)
  refine ⟨⟨k,ag,?_⟩,?_⟩
  · intro y y' x' e'
    rw [l']
    obtain ⟨_,y₀,y₁,_,un⟩ := ag
    rw [← un _ y'] at y₀ y₁
    have jp := prefix_condition sys.iter y₀ o e'
    exact p.fulfil w o a₀ c z sys.iter sub e hit cut a n y'
      (w.basic.2.2.2.2.2.1 _ _ _ y₁ a₀ e') ((cut _).mpr ⟨jp,prefix_early e'⟩)
      ((sys.iter.order _ _ y₀ jp).mpr (fun i j u =>
        ⟨_,((restrict_pair e' i j).mp u).1,.inl rfl⟩))
  unfold agrees
  rw [l'] at k ⊢
  have eq := prior_projects sys.iter o cut (w.pick.1.cuts _ _ a₀ cut).1 sub v d z₀ k w
  rw [readsRows,(s.read_subset w o a₀ c).1.cut G] at eq
  intro p p₀
  rw [← eq]
  exact ⟨fun u => ⟨u,p₀⟩,fun u => u.1⟩

end IU13B2.Dyadic.InternalTree.Loom
