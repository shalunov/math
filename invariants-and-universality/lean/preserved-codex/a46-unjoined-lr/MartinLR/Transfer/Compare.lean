import MartinLR.Transfer.BlockLaw

/-! Charge both tested sets to disjoint classes of inputs. The event
in the first sign excludes comparisons, so the second sign cannot
send the same input to its opposing set. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
set_option maxHeartbeats 240000
set_option maxRecDepth 5000
open FirstJump.AttainmentInternal FirstJump.Minima.Internal
open RR.Internal (Positive bounded_stage)
open Computes


open MartinLR.Grid RR.Internal.Cubical BitOrder
namespace CDF
variable {c x z u v n m j : N M} {f : Fn M} {a b y t r : Real M}

namespace Kernel
variable {k l T r s i h : N M} {H : N M → Fn M} {g : Fn M}
  {I J K L : Γ → N M}

open Charge
variable {P Q E F : N M → Prop} {b₀ d : N M}

def source (H : N M → Fn M) (n : N M) (P : N M → Prop) (i : N M) :=
  ∃ j, j<n ∧ 0<H i j ∧ P j

theorem sourceD (h : Block.Table H) (n : N M) (p : LocalPred M P) :
    LocalPred M (source H n P) := by
  intro Γ A I i
  let j := Num.norm (V.last A)
  exact D.exN ((j.lt (Num.const _)).and (((Num.const _).lt (h i.up j)).and (p j)))

theorem pull (h : Block.Table H) (e : Inside f) (p : LocalPred M P) (q : LocalPred M Q)
    (s : 0<k) (a : ∀ i, i<n → sigma n (H i) = k*T)
    (b : ∀ j, j<n → sigma n (fun i => H i j) = k*f j)
    (mark : ∀ j, Q j → f j = r)
    (forced : ∀ i j, i<n → j<n → 0<H i j → Q j → P i) :
    tally Q n*r ≤ tally P n*T := by
  have c := transport h (fnProd (inside_const k) e) p q a b forced
  have w : cost (fun j => k*f j) Q n = tally Q n*(k*r) := by
    rw [←ind_sum,←sum_rmul (indD q)]
    apply sigma_eq (fnProd (indD q) (fnProd (inside_const _) e))
      (fnProd (indD q) (inside_const _))
    intro j _
    by_cases z : Q j
    · rw [mark j z]
    rw [show Charge.ind Q j = 0 from ite_eq_right z]
    grind
  rw [w,show tally Q n*(k*r)=k*(tally Q n*r) by grind,
    show tally P n*(k*T)=k*(tally P n*T) by grind] at c
  exact dropL s c

theorem price {p a z : N M} (t : 0<n) (s : a+z=n) (span : 3*n*n≤16*a*z)
    (b : a≤p+r) (u : 2*(n*d+z)≤3*(n*d))
    (e : p*(n*d+z)+z*(n*d+a)≤n*(n*d)) : n≤4*d*r := by
  have v := mul_rle b (n*d+z)
  have l := add_bound v (refl (z*(n*d+a)))
  rw [show a*(n*d+z)+z*(n*d+a) = n*(n*d)+(2*a*z) by grind,
    show (p+r)*(n*d+z)+z*(n*d+a)=p*(n*d+z)+z*(n*d+a)+r*(n*d+z) by grind] at l
  have w := ll l (add_bound e (refl _))
  have l : 2*a*z ≤ r*(n*d+z) := by grind only
  have o := mul_lle 8 l
  rw [show 8*(2*a*z) = 16*a*z by grind] at o
  have y := mul_lle (4*r) u
  rw [show 4*r*(2*(n*d+z))=8*(r*(n*d+z)) by grind,
    show 4*r*(3*(n*d))=3*n*(4*d*r) by grind] at y
  exact dropL (mul_pos (show (0:N M)<3 from ltS.mpr (zle _)) t) (ll span (ll o y))


theorem compare {G : N M → Fn M}
    (w : Block.Table H) (w' : Block.Table G) (e : Inside f) (e' : Inside g)
    (p : LocalPred M P) (q : LocalPred M Q) (t : 0<n)
    (k' : 0<k) (l' : 0<l)
    (a : ∀ i, i<n → sigma n (H i) = k*(n*d))
    (a' : ∀ i, i<n → sigma n (G i) = l*(n*d))
    (b : ∀ j, j<n → sigma n (fun i => H i j) = k*f j)
    (b' : ∀ j, j<n → sigma n (fun i => G i j) = l*g j)
    (mark : ∀ j, P j → f j = n*d+tally (no P) n)
    (mark' : ∀ j, ¬P j → g j = n*d+tally P n)
    (span : 3*n*n≤16*tally P n*tally (no P) n)
    (upper : 2*(n*d+tally (no P) n)≤3*(n*d))
    (cover : ∀ i j r, i<n → j<n → r<n →
      0<H i j → 0<G i r → P j → ¬P r → Q j) :
    n≤4*d*tally Q n := by
  let R := fun j => P j ∧ ¬ Q j
  have z : LocalPred M R := fun j => (p j).and (q j).neg
  let S := source H n R
  have s : LocalPred M S := sourceD w n z
  have l := pull w e s z k' a b (fun j g => mark j g.1)
    (fun _ j _ t v r => ⟨j,t,v,r⟩)
  have r := pull w' e' (noD s) (noD p) l' a' b' mark' (by
    rintro i r a b u v ⟨j,z,f,g,m⟩
    exact m (cover _ _ _ a z b f u g v))
  have y := add_bound l r
  rw [show tally S n*(n*d)+tally (no S) n*(n*d)=(tally S n+tally (no S) n)*(n*d)
    by grind,Charge.split s] at y
  have c : tally P n≤tally R n+tally Q n :=
    tally_union z q p (fun j _ b => or_iff_not_imp_right.mpr (fun h => ⟨b,h⟩))
  exact price t (Charge.split p n) span c upper y

end Kernel
end CDF
end MartinLR.Transfer

