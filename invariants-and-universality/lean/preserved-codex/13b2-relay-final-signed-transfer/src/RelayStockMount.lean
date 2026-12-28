import RelayStockRelate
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
variable {O' : IU11121.Forcing.Order V.toSets} {M' : Presentation O'}
variable {liftTo : ∀ {B : Set V.obj}, Generic O' B → Set V.obj}
variable {goBack : ∀ {G : Set V.obj}, Generic O G → Set V.obj}


theorem back_cut (c : Cut V P J Q) (d : Cut V Q i A) (j : V.sub i J) :
    Cut V P i A := by
  intro p
  rw [d,c]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,fun _ z => j _ (h.2 _ z)⟩,h.2⟩⟩

theorem originalSlices (sys : System V P L T D₀ φ ψ) (c : Cut V P J Q)
    (j : V.mem J V.omegaTwo)
    (N : Presentation (internalOrder (cut_order sys.iter.orderOn c)))
    (h : onDeck V J N.carrier N.edges i a A C₀ R H) :
    ∃ (d : Cross.Stage V P L T D₀ A C₀ i), ∃ N₁ Y₁ U₁ S₁, Mounted d N₁ Y₁ U₁ S₁ ∧
      d.site.carrier = A ∧ edgeCut V L A R ∧ onPairs V C₀ N.edges L ∧ sheetPool V i C₀ H := by
  obtain ⟨m,rfl,b,u,l,t⟩ := h
  rw [cut_carrier (sys := sys) (c₀ := c) N] at b u
  have j₀ := ord_mem V.laws.omegaTwo_spec.1.1 j
  have sub : V.sub (V.succ i) J := fun _ v => ((V.mem_succ _ _).mp v).elim (j₀.1 _ m _)
    (fun r => r.symm ▸ m)
  have i₀ := V.laws.omegaTwo_spec.1.1.1 _ j _ m
  obtain ⟨d,_,_,_,_,w⟩ := mount sys i₀ (back_cut c b (j₀.1 _ m)) (back_cut c u sub)
  have x : d.site.carrier = A := graph_carrier _
  have e₀ : onPairs V A N.edges L := fun _ p _ q =>
    cut_pairs (sys := sys) (c₀ := c) N ((b _).mp p).1 ((b _).mp q).1
  refine ⟨_,_,_,_,_,w,x,?_,fun _ p _ q =>
    cut_pairs (sys := sys) (c₀ := c) N ((u _).mp p).1 ((u _).mp q).1,t.pool ?_⟩
  · intro z
    constructor
    · intro y
      obtain ⟨p,q,a,b,rfl⟩ := ((l _).mp y).2
      exact ⟨(e₀ _ a _ b).mp ((l _).mp y).1,p,q,a,b,rfl⟩
    rintro ⟨y,p,q,a,b,rfl⟩
    exact (l _).mpr ⟨(e₀ _ a _ b).mpr y,p,q,a,b,rfl⟩
  intro p v q r
  have p₀ := ((d.right _).mp v).1
  have t₀ := (sys.iter.projections.restrict _ i₀ _ _ p₀ r).1
  exact (d.right _).mpr ⟨t₀,fun _ y => (V.mem_succ _ _).mpr (.inl (prefix_early r _ y))⟩

end IU13B2.Dyadic.InternalTree.Loom
