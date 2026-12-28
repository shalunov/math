import ShuttleLex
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

variable {Γ : V.obj} {forms : List Formula} {r₀ : Nat → V.obj}

theorem square_total (d : ordinalSquare V α X R) :
    ∃ β₀ f, V.Map f X β₀ ∧ V.Onto f X β₀ ∧ Segment V X R f := by
  obtain ⟨_,_,_,h,w,i⟩ := Fragment.universe_above V (V.pair X R)
  have t := h.transitive _ w _ ((V.laws.pair_spec _ _ _).mpr (.inl rfl))
  have e := h.transitive _ w _ ((V.laws.pair_spec _ _ _).mpr (.inr rfl))
  obtain ⟨A,B,f,_,_,k⟩ := assembly (stage h i) t e
  have eq : A = X := by
    apply V.laws.ext
    intro x
    refine ⟨fun m => ((k.domain _).mp m).1,?_⟩
    intro m
    by_contra n
    obtain ⟨C',u⟩ := V.cut X (V.env A) (fun s => ¬ V.mem (s 0) (s 1)) (by int16410)
    obtain ⟨y,l,p⟩ := square_first d (S := C') (fun _ v => ((u _).mp v).1) ((u _).mpr ⟨m,n⟩)
    obtain ⟨y₀,z⟩ := (u _).mp l
    exact k.insert (stage h i) t e y₀ z
      (fun a b r => Classical.byContradiction fun v => p _ ((u _).mpr ⟨b,v⟩) r)
  subst A
  obtain ⟨Y,l⟩ := V.cut B (push X (V.env f))
    (fun s => ∃ x, V.mem x (s 1) ∧ V.atPair (s 2) x (s 0)) (by int16410)
  refine ⟨Y,f,⟨k.graph.1,fun x a => ⟨(l _).mpr
    ⟨(k.graph.2 _ a).1,x,a,(k.graph.2 _ a).2⟩,(k.graph.2 _ a).2⟩⟩,?_,k.segment⟩
  intro y b
  obtain ⟨_,x,u,v⟩ := (l _).mp b
  exact ⟨_,u,map_at k.graph v⟩

theorem square_line (d : ordinalSquare V α X R) (i : V.mem x X) (j : V.mem y X) :
    x = y ∨ V.atPair R x y ∨ V.atPair R y x := by
  obtain ⟨a,b,a₀,b₀,rfl⟩ := (d.2.1 _).mp i
  obtain ⟨u,v,u₀,v₀,rfl⟩ := (d.2.1 _).mp j
  rw [pair_lt d a₀ b₀ u₀ v₀,pair_lt d u₀ v₀ a₀ b₀]
  rcases d.1.2.2 _ _ u₀ a₀ with rfl|p|p
  · rcases d.1.2.2 _ _ v₀ b₀ with rfl|r|r
    · exact .inl rfl
    · exact .inr (.inl (.inr ⟨rfl,r⟩))
    exact .inr (.inr (.inr ⟨rfl,r⟩))
  · exact .inr (.inl (.inl p))
  exact .inr (.inr (.inl p))

theorem square_trans (d : ordinalSquare V α X R) (i : V.mem x X) (j : V.mem y X)
    (k : V.mem z X) (p : V.atPair R x y) (q : V.atPair R y z) : V.atPair R x z := by
  obtain ⟨a,b,a₀,b₀,rfl⟩ := (d.2.1 _).mp i
  obtain ⟨u,v,u₀,v₀,rfl⟩ := (d.2.1 _).mp j
  obtain ⟨s,t,s₀,t₀,rfl⟩ := (d.2.1 _).mp k
  apply (pair_lt d a₀ b₀ s₀ t₀).mpr
  rcases (pair_lt d a₀ b₀ u₀ v₀).mp p with n|⟨rfl,n⟩ <;>
    rcases (pair_lt d u₀ v₀ s₀ t₀).mp q with m|⟨rfl,m⟩
  · exact .inl (d.1.2.1 _ a₀ _ n _ m)
  · exact .inl n
  · exact .inl m
  exact .inr ⟨rfl,d.1.2.1 _ b₀ _ n _ m⟩

end IU13B2.Dyadic.InternalTree.Loom
