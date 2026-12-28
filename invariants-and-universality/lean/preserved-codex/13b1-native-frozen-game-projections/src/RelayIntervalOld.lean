import RelayIntervalPieces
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

theorem closedTests.cover (t : closedTests V A) (c : RealizedSeries V f r g H)
    (o : ZeroRule V g) :
    ∃ Z T, BorelC V Z ∧ V.Map T V.omega (V.power (C V)) ∧
      (∀ j, V.mem j V.omega → PartOf V V.omega (C V) A H r j (V.app T j)) ∧
      UnionOf V T Z ∧ ∀ x y, V.mem x (C V) → V.atPair f x y → (V.mem x Z ↔ V.atPair A x y) := by
  obtain ⟨T,m,p⟩ := trace_parts V A H r
  obtain ⟨Z,w⟩ := union_of m
  have d₁ := c.2.2.1
  refine ⟨_,_,borel_union m (fun _ u => t.part d₁ o u (p _ u)) w,m,p,w,?_⟩
  intro x y i a
  obtain ⟨b,j,k,l⟩ := c.2.2.2 _ _ a
  have at₁ (j) (q : V.mem j V.omega) :
      V.mem x (V.app T j) ↔ Piece V V.omega (C V) r j x ∧ V.atPair A x y := by
    rw [part_iff d₁ q (p j q),and_iff_right i]
    apply and_congr_right
    intro z
    rw [((d₁.2 j q).2.2 x i z).1,map_at c.2.1.1 b]
  rw [w]
  exact ⟨fun ⟨_,q,h⟩ => ((at₁ _ q).mp h).2,fun h => ⟨_,k,(at₁ _ k).mpr ⟨in_piece k l,h⟩⟩⟩

theorem closedTests.old (u : Generic (first V) G) (i : Inclusion (Ext u) E)
    (k : ∀ t, i.j (ck u t) = e.j t) {r g H A : E.obj}
    (a : closedTests E A) (d : RealizedSeries E (i.j (Dyadic.F u)) r g H)
    (h : V.Rel (C V) (C V) B (fun x y => E.atPair A (e.j x) (e.j y))) :
    ∃ Z T, OldTrace e B g Z ∧ E.Map T E.omega (E.power (C E)) ∧
      (∀ j, E.mem j E.omega → PartOf E E.omega (C E) A H r j (E.app T j)) ∧
      UnionOf E T Z := by
  obtain ⟨Z,T,b,m,p,w,q⟩ := a.cover d (zero_rule u i k d)
  refine ⟨Z,T,⟨b,?_⟩,m,p,w⟩
  have l := lift_map i (f_total u)
  rw [k] at l
  intro x n
  obtain ⟨y,t,u₁⟩ := (e.members _ _).mp (l.2 _ ((e.mem _ _).mpr n)).1
  have y' := (l.2 _ ((e.mem _ _).mpr n)).2
  rw [←u₁] at y'
  exact ⟨y,t,(map_at d.2.1.1 (d.2.2.2 _ _ y').1).symm,
    (q _ _ (old_real e n) y').trans (h.2 _ _ n t).symm⟩

end IU13B2.Dyadic.InternalTree.Loom
