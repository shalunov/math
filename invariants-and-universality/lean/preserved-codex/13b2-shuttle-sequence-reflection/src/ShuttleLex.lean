import ShuttleAlternative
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

def ordinalSquare (V : ZFCModel.{0}) (α X R : V.obj) :=
  V.Ordinal α ∧ V.Product α α X ∧
    V.Rel X X R (fun x y => ∃ a b i j, x = V.ordered a b ∧ y = V.ordered i j ∧
      (V.mem i a ∨ (a = i ∧ V.mem j b)))

theorem square_exists (o : V.Ordinal α) : ∃ X R, ordinalSquare V α X R := by
  obtain ⟨X,h⟩ := V.cartesian α α
  obtain ⟨R,r⟩ := V.relate X X (V.env α) (fun s => ∃ a b i j, s 0 = V.ordered a b ∧
      s 1 = V.ordered i j ∧ (V.mem i a ∨ (a = i ∧ V.mem j b))) (by int16410)
  exact ⟨X,R,o,h,r⟩

theorem pair_lt (d : ordinalSquare V α X R) (a₀ : V.mem a α) (b₀ : V.mem b α)
    (i₀ : V.mem i α) (j₀ : V.mem j α) :
    V.atPair R (V.ordered a b) (V.ordered i j) ↔ V.mem i a ∨ (a = i ∧ V.mem j b) := by
  rw [d.2.2.2 _ _ ((d.2.1 _).mpr ⟨a,b,a₀,b₀,rfl⟩) ((d.2.1 _).mpr ⟨i,j,i₀,j₀,rfl⟩)]
  refine ⟨?_,fun k => ⟨a,b,i,j,rfl,rfl,k⟩⟩
  rintro ⟨_,_,_,_,e,l,h⟩
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) e
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) l
  exact h

theorem square_first (d : ordinalSquare V α X R) (h : V.sub S X) (m : V.mem x S) :
    ∃ y, V.mem y S ∧ ∀ z, V.mem z S → ¬ V.atPair R y z := by
  obtain ⟨I,u⟩ := V.cut α (V.env S) (fun s => ∃ y, V.atPair (s 1) (s 0) y) (by int16410)
  change ∀ i, V.mem i I ↔ V.mem i α ∧ ∃ y, V.atPair S i y at u
  obtain ⟨i,j,b,_,rfl⟩ := (d.2.1 _).mp (h _ m)
  have i₀ := (u _).mpr ⟨b,j,m⟩
  obtain ⟨a,q,p⟩ := V.laws.foundation I (fun e => V.laws.empty_spec _ (e ▸ i₀))
  obtain ⟨a₀,t,k⟩ := (u _).mp q
  obtain ⟨J,v⟩ := V.cut α (push S (V.env a)) (fun s => V.atPair (s 1) (s 2) (s 0)) (by int16410)
  change ∀ j, V.mem j J ↔ V.mem j α ∧ V.atPair S a j at v
  obtain ⟨_,_,_,n,e⟩ := (d.2.1 _).mp (h _ k)
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) e
  have j₀ := (v _).mpr ⟨n,k⟩
  obtain ⟨y,w,l⟩ := V.laws.foundation J (fun e => V.laws.empty_spec _ (e ▸ j₀))
  obtain ⟨y₀,y₁⟩ := (v _).mp w
  refine ⟨_,y₁,?_⟩
  intro z z₀ r
  obtain ⟨c,f,c₀,f₀,rfl⟩ := (d.2.1 _).mp (h _ z₀)
  rcases (pair_lt d a₀ y₀ c₀ f₀).mp r with g|⟨rfl,g⟩
  · exact p _ g ((u _).mpr ⟨c₀,f,z₀⟩)
  exact l _ g ((v _).mpr ⟨f₀,z₀⟩)

end IU13B2.Dyadic.InternalTree.Loom
