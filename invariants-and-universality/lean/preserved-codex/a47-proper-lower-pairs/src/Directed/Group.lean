import Directed.Even
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted Inverse
noncomputable section
namespace Directed
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w : N M} {a b c f o : Fn M}
variable {B C X Y Z R P Q T U V W G : Real M}
variable {x y z : Γ → Real M} {p q : Γ → N M}
variable {J : Real M → M.obj} {H : M.obj}
open Classical Computes
set_option maxHeartbeats 550000
set_option maxRecDepth 2000


namespace Product
variable {π u v x₀ y₀ r₀ : Fn M} {r : N M}
set_option maxHeartbeats 1400000

namespace Letter
open PrimeRow
variable {u₀ p₀ q₀ h₀ a₀ b₀ c₀ d₀ : N M}

namespace Alt
variable {x₁ x₂ y₁ y₂ z₁ z₂ i₁ i₂ : N M}

theorem mul_assoc (h : 1 < n) (a : i < order n) (b : j < order n) (c : k < order n) :
    mul n (mul n i j) k = mul n i (mul n j k) := by
  have d := (mul_spec h a b).1
  have e := (mul_spec h b c).1
  apply faithful h _ _ (mul_spec h d c).1 (mul_spec h a e).1
  intro x
  rw [←(mul_spec h d c).2,←(mul_spec h a e).2,←(mul_spec h a b).2,←(mul_spec h b c).2]

theorem onto (h : 1 < n) (a : i < order n) (b : j < order n) :
    ∃ x, x < order n ∧ mul n i x = j := by
  let T := fun z => ∃ x, x < order n ∧ mul n i x = z
  have u : Inside (mul n i) :=
    ((operationPC (Null M)).ap ((kon n).pair ((kon i).pair ident))).1
  have g := mul_latin h
  have c : Card T (order n) :=
    (segment_card _).map u (fun _ _ p q y => (g.cancel a p a q (.inl rfl) y).2) (fun _ => Iff.rfl)
  apply Classical.byContradiction
  intro y
  have t : Card (fun z => T z ∨ z = j) (S (order n)) := c.insert y (fun _ => Iff.rfl)
  have l : S (order n) ≤ order n :=
    t.subset (segment_card _) (by rintro z (⟨x,d,rfl⟩|rfl);exact g.closed a d;exact b)
  exact ir _ (Sle.mp l)

theorem units (h : 1 < n) : ∃ e, e < order n ∧ (∀ i, act n e i = i) ∧
    ∀ i, i < order n → mul n e i = i ∧ mul n i e = i ∧
      ∃ j, j < order n ∧ mul n i j = e ∧ mul n j i = e := by
  obtain ⟨e,w,z⟩ := identity h
  have g := mul_latin h
  have l (i : N M) (a : i < order n) : mul n e i = i :=
    faithful h _ _ (g.closed w a) a fun t => by rw [←(mul_spec h w a).2,z]
  have r (i : N M) (a : i < order n) : mul n i e = i :=
    faithful h _ _ (g.closed a w) a fun t => by rw [←(mul_spec h a w).2,z]
  refine ⟨e,w,z,fun i a => ⟨l _ a,r _ a,?_⟩⟩
  obtain ⟨j,b,t⟩ := onto h a w
  refine ⟨j,b,t,(g.cancel a (g.closed b a) a w (.inl rfl) ?_).2⟩
  rw [←mul_assoc h a b a,t,l _ a,r _ a]

theorem even_numbering (h : 1 < n) : ev (order n) = fact n ∧
    (∀ f : Fn M, Even n f ↔ Listed n f) ∧ Faithful n ∧
    (∀ i, i < order n → Permutes n i) ∧
    (∀ i j, i < order n → j < order n →
      mul n i j < order n ∧ ∀ k, act n i (act n j k) = act n (mul n i j) k) :=
  ⟨order_eq h,alternating h,faithful h,fun _ => permutes h,fun _ _ => mul_spec h⟩

end Alt
end Letter

end Product

end Directed
