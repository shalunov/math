import RelayFilterViews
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

theorem reveals_of_rows {Φ : V.obj → V.obj → Prop} (r : V.Rel X Y R Φ)
    (u : ∀ x, x ∈ G ↔ V.mem x X ∧ ∀ y, V.mem y Y → Φ x y → y ∈ I) :
    reveals V I G := by
  intro E e B h
  obtain ⟨C',c⟩ := E.cut (e.j X) (push (e.j Y) (push (e.j R) (E.env B)))
    (fun s => ∀ y, E.mem y (s 1) → E.atPair (s 2) (s 0) y → E.mem y (s 3)) (by int16410)
  change ∀ x, E.mem x C' ↔ E.mem x (e.j X) ∧
    ∀ y, E.mem y (e.j Y) → E.atPair (e.j R) x y → E.mem y B at c
  refine ⟨C',fun x => (c x).trans ?_⟩
  constructor
  · rintro ⟨m,w⟩
    obtain ⟨p,i,rfl⟩ := (e.members _ _).mp m
    refine ⟨p,(u _).mpr ⟨i,?_⟩,rfl⟩
    intro y j a
    obtain ⟨z,l,d⟩ := (h _).mp (w _ ((e.mem _ _).mpr j)
      ((e.graph _ _ _).mpr ((r.2 _ _ i j).mpr a)))
    exact e.inj _ _ d ▸ l
  rintro ⟨p,b,rfl⟩
  obtain ⟨i,f⟩ := (u _).mp b
  refine ⟨(e.mem _ _).mpr i,?_⟩
  intro y j a
  obtain ⟨z,l,rfl⟩ := (e.members _ _).mp j
  exact (h _).mpr ⟨z,f _ l ((r.2 _ _ i l).mp ((e.graph _ _ _).mp a)),rfl⟩

theorem reveals_up {Φ : V.obj → V.obj → Prop} (r : V.Rel X Y R Φ)
    (s : ∀ p ∈ G, V.mem p X)
    (u : ∀ y, y ∈ I ↔ V.mem y Y ∧
      ∃ p ∈ G, ∃ x, V.mem x Y ∧ Φ p x ∧ V.atPair L x y) :
    reveals V G I := by
  intro E e B h
  obtain ⟨C',c⟩ := E.cut (e.j Y) (push B (push (e.j Y) (push (e.j R) (E.env (e.j L)))))
    (fun t => ∃ p, E.mem p (t 1) ∧ ∃ x, E.mem x (t 2) ∧
      E.atPair (t 3) p x ∧ E.atPair (t 4) x (t 0)) (by int16410)
  change ∀ y, E.mem y C' ↔ E.mem y (e.j Y) ∧
    ∃ p, E.mem p B ∧ ∃ x, E.mem x (e.j Y) ∧
      E.atPair (e.j R) p x ∧ E.atPair (e.j L) x y at c
  refine ⟨C',fun y => (c y).trans ?_⟩
  constructor
  · rintro ⟨m,p,a,x,b,d,f⟩
    obtain ⟨q,i,rfl⟩ := (e.members _ _).mp m
    obtain ⟨p',j,rfl⟩ := (h _).mp a
    obtain ⟨x',l,rfl⟩ := (e.members _ _).mp b
    exact ⟨q,(u _).mpr ⟨i,p',j,x',l,(r.2 _ _ (s _ j) l).mp ((e.graph _ _ _).mp d),
      (e.graph _ _ _).mp f⟩,rfl⟩
  rintro ⟨q,m,rfl⟩
  obtain ⟨i,p,j,x,l,d,f⟩ := (u _).mp m
  exact ⟨(e.mem _ _).mpr i,_,(h _).mpr ⟨p,j,rfl⟩,_,(e.mem _ _).mpr l,
    (e.graph _ _ _).mpr ((r.2 _ _ (s _ j) l).mpr d),(e.graph _ _ _).mpr f⟩

end IU13B2.Dyadic.InternalTree.Loom
