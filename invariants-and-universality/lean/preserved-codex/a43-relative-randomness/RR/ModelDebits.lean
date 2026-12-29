import RR.ModelPairLaw
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {Γ : Type u} {A : Ctx M Γ} {x y z r W : Real M} {i j k n m s e : N M}

namespace Listing
open Computes IU8114.Finite
variable {a b c d f : Fn M}

variable {P Q : N M → Real M → Prop}

namespace Lottery
namespace Shift

variable {U V₀ P₀ Q₀ Z : Real M → Prop} {b w t d l : N M}

def Debit (n x y q a : N M) :=
  stretch x q ≤ plus (stretch y q) (stretch a n)

namespace Debit
variable {x y z p q a b : N M}
theorem level (h : Debit n x y q a) (l : N M) :
    Debit (plus n l) (stretch x l) (stretch y l) q a := by
  have v := stretch_mono l h
  rwa [stretch_add,stretch_swap x,stretch_swap y,←stretch_assoc a] at v

theorem more (h : Debit n x y q a) (l : N M) :
    Debit n x y (plus q l) (stretch a l) := by
  have v := stretch_mono l h
  rwa [stretch_add,←stretch_assoc x,←stretch_assoc y,stretch_swap a] at v

theorem less (h : Debit n x y (plus q l) (stretch a l)) :
    Debit n x y q a := by
  unfold Debit at h
  rw [stretch_assoc,stretch_assoc,stretch_swap a,←stretch_add] at h
  exact cancel_stretch h

theorem weaken (h : Debit n x y q a) (u : a ≤ b) : Debit n x y q b :=
  ll h (monoR _ (stretch_mono _ u))

theorem combine (h : Debit n x y q a) (u : Debit n y z q b) :
    Debit n x z q (plus a b) := by
  apply ll h
  apply ll (monoL _ u)
  rw [add_assoc,comm (stretch b _),stretch_add]
  exact refl _

theorem unscale (h : Debit (plus q l) x y q a) : x ≤ plus y (stretch a l) := by
  unfold Debit at h
  rw [comm q l,stretch_assoc,←stretch_add] at h
  exact cancel_stretch h

end Debit

def Price (U V : Real M → Prop) (q a : N M) :=
  ∀ k, ∃ n P Q, Region M P ∧ Local n P ∧ Region M Q ∧ Local n Q ∧
    Thin (fun x => U x ∧ ¬P x) (plus q k) ∧ Thin (fun x => Q x ∧ ¬V x) (plus q k) ∧
    Debit n (size P n) (size Q n) (plus q k) (S (stretch a k))

def Discrepancy (X Y : Real M → Real M) (q a : N M) :=
  ∀ Z, Region M Z → Inc Z → Overt Z →
    Price (fun x => Z (X x)) (fun x => Z (Y x)) q a

theorem compare (u : Region M U) (p : Region M P₀) (l : Local n U) (r : Local n P₀)
    (v : Thin (fun x => U x ∧ ¬P₀ x) b) :
    Debit n (size U n) (size P₀ n) b 1 := by
  let T := fun x => U x ∧ ¬P₀ x
  have g : Region M T := fun x => (u x).and (p x).neg
  have f : Local n T := fun x y e h => ⟨l _ _ e h.1,r.neg _ _ e h.2⟩
  have m : size U n ≤ plus (size P₀ n) (size T n) := by
    apply union_count (size_card u _) (size_card p _) (size_card g _)
      (slice_local p _) (slice_local g _)
    rintro _ ⟨x,rfl,a⟩
    by_cases h : P₀ x
    · exact .inl ⟨_,rfl,h⟩
    exact .inr ⟨_,rfl,a,h⟩
  apply ll (stretch_mono b m)
  rw [stretch_add]
  exact monoR _ (clopen_price g f v)

theorem relevel (u : Region M U) (v : Region M V₀) (a : Local n U) (r : Local n V₀)
    (h : Debit n (size U n) (size V₀ n) b d) (p : n ≤ m) :
    Debit m (size U m) (size V₀ m) b d := by
  obtain ⟨j,rfl⟩ := apart p
  rw [size_scale u a,size_scale v r]
  exact h.level j

theorem descend (u : Region M U) (v : Region M V₀) (a : Local n U) (r : Local n V₀)
    (h : Debit (plus n m) (size U (plus n m)) (size V₀ (plus n m)) b d) :
    Debit n (size U n) (size V₀ n) b d := by
  unfold Debit at h
  rw [size_scale u a,size_scale v r,stretch_swap,stretch_swap (size V₀ _),
    stretch_assoc,←stretch_add] at h
  exact cancel_stretch h

end Shift
end Lottery
end Listing
end RR.Internal
