import RR.ModelUniform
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

namespace Path
open Reading
variable {T U V : N M → Real M → Real M} {g : Real M → Real M} {E : Real M}

def Preserves (T : N M → Real M → Real M) (m : N M) :=
  ∀ i, i < m → ∀ x, degree x = degree (T i x)

def Undo (U V : N M → Real M → Real M) (n : N M) :=
  ∀ i, i < n → ∀ x, V i (U i x) = x

def leg (T V : N M → Real M → Real M) (i : N M) (x : Real M) :=
  T (lo i) (V (hi i) x)

theorem legD (d : FamilyD M T) (v : FamilyD M V) : FamilyD M (leg T V) :=
  fun i x => d i.lo (v i.hi x)

def Works (B : Real M) (b : N M) (p : Op M) (g : Real M → Real M)
    (T U : N M → Real M → Real M) (m n k : N M) :=
  ∀ G, Region M G → (∀ x, G x → ¬OpenAt B b x) → Sparse G T U m n k →
    ∀ w l, labels w l m → Correct G (visible g) T w l p

/-- The bank and exceptional code are chosen *before* pruning. The
two rows used at a step ask for no correctness at the unshifted
intermediate point. -/
theorem banks (ad : AD M) (w : Field (fun x => (g x).v)) (s : Small E)
    (inv : ∀ x y, ¬AllOpen E x → ¬AllOpen E y → degree x = degree y →
      degree (g x) = degree (g y))
    (d : FamilyD M T) (e : FamilyD M U) (v : FamilyD M V)
    (a : Aligned T U m n) (t : Preserves T m) (u : Preserves U n) (o : Undo U V n)
    (r : Reliable n k i) (b : N M) :
    ∃ (B : Real M) (p : Op M), Bound B b ∧
      (∀ x, ¬OpenAt B b x → ¬AllOpen E x) ∧ Works B b p g T U m n k := by
  obtain ⟨D,p,j,l,h⟩ := two_endpoints ad w s inv e (S b) n
  obtain ⟨F,q,y,_,z⟩ := two_endpoints ad w s inv (legD d v) (S b) (cp m n)
  have j' : Thin (OpenAt D (S b)) (S b) := ⟨D,j,fun _ => id⟩
  have y' : Thin (OpenAt F (S b)) (S b) := ⟨F,y,fun _ => id⟩
  obtain ⟨B,c,hb⟩ := j'.either y'
  have d₁ (x) (f : ¬OpenAt B b x) : ¬OpenAt D (S b) x := fun p => f (hb _ (.inl p))
  have d₂ (x) (f : ¬OpenAt B b x) : ¬OpenAt F (S b) x := fun p => f (hb _ (.inr p))
  let L : Engine M := ⟨p,q,n,i⟩
  obtain ⟨P,jp⟩ := L.bank
  refine ⟨B,P,c,fun x t => l _ (d₁ x t),?_⟩
  intro G f sub sparse w' l' e'
  apply correct d e f (visible_map w) a sparse r _ jp e'
  constructor
  · intro j t x g₁ g₂
    exact h j t x (d₁ _ (sub _ g₁)) (d₁ _ (sub _ g₂)) (u j t x)
  intro j tj k tk x g₁ g₂
  have bound : cp j k < cp m n := cp_lt (llt (monoL _ (le_of_lt tj)) (strictR _ tk))
  have eq : leg T V (cp j k) (U k x) = T j x := by
    simp only [leg,lo_cp,hi_cp,o _ tk x]
  have hx := z _ bound (U k x) (d₂ _ (sub _ g₁))
  rw [eq] at hx
  exact hx (d₂ _ (sub _ g₂)) ((u k tk x).symm.trans (t j tj x))

end Path

end Listing
end RR.Internal
