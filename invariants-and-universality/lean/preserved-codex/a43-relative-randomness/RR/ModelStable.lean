import RR.ModelAction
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
variable {T U : N M → Real M → Real M} {w : N M} {G : Real M → Prop}
variable {H : Real M → Real M} {L : Engine M} {p : Op M}

def misses (G : Real M → Prop) (U : N M → Real M → Real M) (x : Real M) (j : N M) :=
  ¬ G (U j x)

def Sparse (G : Real M → Prop) (T U : N M → Real M → Real M) (m n k : N M) :=
  (∀ x, G x → tally (misses G U x) n ≤ k) ∧
  (∀ s, s < m → ∀ y, G (T s y) → tally (misses G U y) n ≤ k)

def Edges (G : Real M → Prop) (H : Real M → Real M)
    (T U : N M → Real M → Real M) (m : N M) (L : Engine M) :=
  (∀ j, j < L.count → ∀ x, G x → G (U j x) →
    applyAt L.enter j (H x) = H (U j x)) ∧
  (∀ s, s < m → ∀ j, j < L.count → ∀ y, G (U j y) → G (T s y) →
    applyAt L.leave (cp s j) (H (U j y)) = H (T s y))

def Aligned (T U : N M → Real M → Real M) (m n : N M) :=
  ∀ s, s < m → ∀ j, j < n → ∀ x, T s (U j x) = U j (T s x)

def Reliable (n k t : N M) := plus k k < t ∧ plus (plus k k) t ≤ n

theorem step_correct (d : FamilyD M T) (e : FamilyD M U) (g : Region M G)
    (a : Aligned T U m L.count) (b : Sparse G T U m L.count k)
    (r : Reliable L.count k L.need) (f : Edges G H T U m L) (q : L.Solves p)
    (l : labels w n m) (v : s < m) (u : G x) (z : G (T s (act T w n x)))
    (ih : ∀ y, G y → G (act T w n y) → applyAt p (encode w n) (H y) = H (act T w n y)) :
    applyAt p (Engine.node s (encode w n)) (H x) = H (T s (act T w n x)) := by
  let y := act T w n x
  have h (x : Real M) : LocalPred M (misses G U x) := fun j => (g (e j (RV.const x))).neg
  have c := sum_mono (b.1 _ u) (b.2 _ v _ z)
  apply Real.by_mem
  intro i
  rw [←bit_one,←bit_one,q.2]
  apply tally_reliable (h x) (h y) _ _ (llt c r.1) (ll (monoL _ c) r.2)
  · intro Γ A j t
    have o := applyD L.enter t (RV.const (H x))
    have w' := applyD p (Num.const (encode w n)) o
    exact (bitD (applyD L.leave ((Num.const s).cp t) w') (Num.const i)).eq (Num.const _)
  intro j jt h₁ h₂
  have jx := not_not.mp h₁
  have jy := not_not.mp h₂
  have yj := act_commutes d e (fun t u => a t u j jt) l x
  have hy : G (act T w n (U j x)) := yj.symm ▸ jy
  rw [Engine.branch, f.1 j jt x u jx, ih _ jx hy, yj, f.2 _ v _ jt y jy z]

end Path

end Listing
end RR.Internal
