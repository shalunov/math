import RelayOffsetUnion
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

theorem OffsetGraph.image (t : OffsetGraph V a f) (m : V.mem a V.omegaTwo)
    (q : V.mem i V.omegaTwo) (h : ∀ x, V.mem x i → ∃ y, V.atPair f x y) :
    ∃ y, V.mem y V.omegaTwo ∧
      ∀ z, V.mem z y ↔ V.mem z a ∨ ∃ x, V.mem x i ∧ V.atPair f x z := by
  have o := V.laws.omegaTwo_spec.1.1
  obtain ⟨g,v,d⟩ := t.earlier h
  obtain ⟨b,b₀,u⟩ := bounded_map (ordinal_small q) v
  obtain ⟨k,k₀,k₁,k₂⟩ : ∃ k, V.mem k V.omegaTwo ∧ V.sub a k ∧ V.sub b k := by
    rcases ord_compare (ord_mem o m) (ord_mem o b₀) with r|r
    · exact ⟨a,m,refl _,r⟩
    exact ⟨b,b₀,o.2.1 _ b₀ _ r,refl _⟩
  obtain ⟨y,l⟩ := V.cut k (push a (push i (V.env f)))
    (fun s => V.mem (s 0) (s 1) ∨ ∃ x, V.mem x (s 2) ∧ V.atPair (s 3) x (s 0)) (by int16410)
  change ∀ z, V.mem z y ↔ V.mem z k ∧
    (V.mem z a ∨ ∃ x, V.mem x i ∧ V.atPair f x z) at l
  have e (z) : V.mem z y ↔ V.mem z a ∨ ∃ x, V.mem x i ∧ V.atPair f x z := by
    refine (l z).trans (and_iff_right_of_imp ?_)
    rintro (w|⟨x,r,s⟩)
    · exact k₁ _ w
    exact k₂ _ (offset_agree t.good t.good (d _ r) s ▸ u x r)
  have sub : V.sub y k := fun _ z => ((l _).mp z).1
  have lt := ord_mem o k₀
  have ord : V.Ordinal y := by
    refine ⟨?_,fun _ b => lt.2.1 _ (sub _ b),fun _ _ b c => lt.2.2 _ _ (sub _ b) (sub _ c)⟩
    intro z r b w
    apply (e _).mpr
    rcases (e _).mp r with l|⟨x,hx,a'⟩
    · exact .inl (o.2.1 _ m _ l _ w)
    rcases ((t.good _ _ a').2.2.2 _).mp w with l|⟨j,j₀,v⟩
    · exact .inl l
    exact .inr ⟨j,o.2.1 _ q _ hx _ j₀,v⟩
  refine ⟨y,?_,e⟩
  rcases ord_compare ord lt with s|s
  · have eq := V.laws.ext _ _ (fun x => ⟨s x,sub x⟩)
    exact eq ▸ k₀
  exact o.1 _ k₀ _ s

end IU13B2.Dyadic.InternalTree.Loom
