import RelayPressExhaust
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

open IU13B1.Reflection

theorem oldAll1 (e : Inclusion V E) (A : V.obj)
    (F : E.obj → Prop) :
    (∀ i, E.mem i (e.j A) → F i) ↔
      ∀ i, V.mem i A → F (e.j i) := by
  constructor
  · exact fun h i hi => h _ ((e.mem _ _).mpr hi)
  intro h i hi
  obtain ⟨_,mi,rfl⟩ := (e.members _ _).mp hi
  exact h _ mi

theorem oldSome1 (e : Inclusion V E) (A : V.obj)
    (F : E.obj → Prop) :
    (∃ i, E.mem i (e.j A) ∧ F i) ↔
      ∃ i, V.mem i A ∧ F (e.j i) := by
  constructor
  · rintro ⟨i,hi,w⟩
    obtain ⟨_,mi,rfl⟩ := (e.members _ _).mp hi
    exact ⟨_,mi,w⟩
  rintro ⟨i,hi,w⟩
  exact ⟨_,(e.mem _ _).mpr hi,w⟩

theorem oldAll2 (e : Inclusion V E) (A B : V.obj)
    (F : E.obj → E.obj → Prop) :
    (∀ i j, E.mem i (e.j A) → E.mem j (e.j B) → F i j) ↔
      ∀ i j, V.mem i A → V.mem j B → F (e.j i) (e.j j) := by
  constructor
  · exact fun h i j hi hj => h _ _ ((e.mem _ _).mpr hi) ((e.mem _ _).mpr hj)
  intro h i j hi hj
  obtain ⟨_,mi,rfl⟩ := (e.members _ _).mp hi
  obtain ⟨_,mj,rfl⟩ := (e.members _ _).mp hj
  exact h _ _ mi mj

theorem oldSome2 (e : Inclusion V E) (A B : V.obj)
    (F : E.obj → E.obj → Prop) :
    (∃ i j, E.mem i (e.j A) ∧ E.mem j (e.j B) ∧ F i j) ↔
      ∃ i j, V.mem i A ∧ V.mem j B ∧ F (e.j i) (e.j j) := by
  constructor
  · rintro ⟨i,j,hi,hj,w⟩
    obtain ⟨_,mi,rfl⟩ := (e.members _ _).mp hi
    obtain ⟨_,mj,rfl⟩ := (e.members _ _).mp hj
    exact ⟨_,_,mi,mj,w⟩
  rintro ⟨i,j,hi,hj,w⟩
  exact ⟨_,_,(e.mem _ _).mpr hi,(e.mem _ _).mpr hj,w⟩

theorem oldAll3 (e : Inclusion V E) (A B C : V.obj)
    (F : E.obj → E.obj → E.obj → Prop) :
    (∀ i j k, E.mem i (e.j A) → E.mem j (e.j B) → E.mem k (e.j C) → F i j k) ↔
      ∀ i j k, V.mem i A → V.mem j B → V.mem k C → F (e.j i) (e.j j) (e.j k) := by
  constructor
  · exact fun h i j k hi hj hk => h _ _ _ ((e.mem _ _).mpr hi) ((e.mem _ _).mpr hj) ((e.mem _ _).mpr hk)
  intro h i j k hi hj hk
  obtain ⟨_,mi,rfl⟩ := (e.members _ _).mp hi
  obtain ⟨_,mj,rfl⟩ := (e.members _ _).mp hj
  obtain ⟨_,mk,rfl⟩ := (e.members _ _).mp hk
  exact h _ _ _ mi mj mk

theorem oldSome3 (e : Inclusion V E) (A B C : V.obj)
    (F : E.obj → E.obj → E.obj → Prop) :
    (∃ i j k, E.mem i (e.j A) ∧ E.mem j (e.j B) ∧ E.mem k (e.j C) ∧ F i j k) ↔
      ∃ i j k, V.mem i A ∧ V.mem j B ∧ V.mem k C ∧ F (e.j i) (e.j j) (e.j k) := by
  constructor
  · rintro ⟨i,j,k,hi,hj,hk,w⟩
    obtain ⟨_,mi,rfl⟩ := (e.members _ _).mp hi
    obtain ⟨_,mj,rfl⟩ := (e.members _ _).mp hj
    obtain ⟨_,mk,rfl⟩ := (e.members _ _).mp hk
    exact ⟨_,_,_,mi,mj,mk,w⟩
  rintro ⟨i,j,k,hi,hj,hk,w⟩
  exact ⟨_,_,_,(e.mem _ _).mpr hi,(e.mem _ _).mpr hj,(e.mem _ _).mpr hk,w⟩

theorem oldAll4 (e : Inclusion V E) (A B C D : V.obj)
    (F : E.obj → E.obj → E.obj → E.obj → Prop) :
    (∀ i j k l, E.mem i (e.j A) → E.mem j (e.j B) → E.mem k (e.j C) → E.mem l (e.j D) → F i j k l) ↔
      ∀ i j k l, V.mem i A → V.mem j B → V.mem k C → V.mem l D → F (e.j i) (e.j j) (e.j k) (e.j l) := by
  constructor
  · exact fun h i j k l hi hj hk hl => h _ _ _ _ ((e.mem _ _).mpr hi) ((e.mem _ _).mpr hj) ((e.mem _ _).mpr hk) ((e.mem _ _).mpr hl)
  intro h i j k l hi hj hk hl
  obtain ⟨_,mi,rfl⟩ := (e.members _ _).mp hi
  obtain ⟨_,mj,rfl⟩ := (e.members _ _).mp hj
  obtain ⟨_,mk,rfl⟩ := (e.members _ _).mp hk
  obtain ⟨_,ml,rfl⟩ := (e.members _ _).mp hl
  exact h _ _ _ _ mi mj mk ml

theorem oldSome4 (e : Inclusion V E) (A B C D : V.obj)
    (F : E.obj → E.obj → E.obj → E.obj → Prop) :
    (∃ i j k l, E.mem i (e.j A) ∧ E.mem j (e.j B) ∧ E.mem k (e.j C) ∧ E.mem l (e.j D) ∧ F i j k l) ↔
      ∃ i j k l, V.mem i A ∧ V.mem j B ∧ V.mem k C ∧ V.mem l D ∧ F (e.j i) (e.j j) (e.j k) (e.j l) := by
  constructor
  · rintro ⟨i,j,k,l,hi,hj,hk,hl,w⟩
    obtain ⟨_,mi,rfl⟩ := (e.members _ _).mp hi
    obtain ⟨_,mj,rfl⟩ := (e.members _ _).mp hj
    obtain ⟨_,mk,rfl⟩ := (e.members _ _).mp hk
    obtain ⟨_,ml,rfl⟩ := (e.members _ _).mp hl
    exact ⟨_,_,_,_,mi,mj,mk,ml,w⟩
  rintro ⟨i,j,k,l,hi,hj,hk,hl,w⟩
  exact ⟨_,_,_,_,(e.mem _ _).mpr hi,(e.mem _ _).mpr hj,(e.mem _ _).mpr hk,(e.mem _ _).mpr hl,w⟩

end IU13B2.Dyadic.InternalTree.Loom
