import MartinLR.Transfer.MeshLaw

/-! Exact effect of subdivision on both choices of signed density. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
set_option maxHeartbeats 360000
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

namespace Mesh
variable {b m w a : N M} {F : Γ → Fn M} {W X : Γ → N M}

open Charge
variable {E Q : N M → Prop} {d : N M}

def liftEvent (b m h : N M) (E : N M → Prop) := fun w => E (shrink b m h w)

theorem eventD (b m h : N M) (u : LocalPred M E) :
    LocalPred M (liftEvent b m h E) := fun i => u ((FnV.fixed (shrink_in b m h)).call i)

theorem mass (b m h : N M) (u : LocalPred M E) :
    tally (liftEvent b m h E) (volume (b*m) h) = volume m h*tally E (volume b h) := by
  rw [←ind_sum,←ind_sum]
  exact integral b m h (indD u)

theorem factor (a : x≤v) (k : N M) :
    IU823FO.cut (k*v) (k*x) = k*IU823FO.cut v x := by
  obtain ⟨z,rfl⟩ := apart a
  rw [cut_plus,plus_eq,show k*(x+z)=k*x+k*z by grind,←plus_eq,cut_plus]

theorem volume_eq (b m h : N M) : volume (b*m) h = volume m h*volume b h :=
  (mul_size _ _ _).trans (times_comm _ _)

theorem enough (u : LocalPred M E) (n : N M) (p : 2≤d) :
    tally E n≤n*d := by
  have a : tally E n≤n := ll (leP _ _) (.inl (Charge.split u _))
  exact ll a (ll (.inl (times_one n).symm) (mul_lle n (ll (le_of_lt (IU823FO.next _)) p)))

theorem plus_lift (b m h : N M) (u : LocalPred M E) (p : 2≤d) :
    up (liftEvent b m h E) (volume (b*m) h) d =
      fun i => volume m h*spread b m h (up E (volume b h) d) i := by
  funext i
  unfold up
  rw [mass _ _ _ u,show no (liftEvent b m h E)=liftEvent b m h (no E) from rfl,
    mass _ _ _ (noD u),volume_eq,
    show volume m h*volume b h*d=volume m h*(volume b h*d) by grind,
    factor (enough u _ p)]
  unfold spread Charge.weight liftEvent
  split <;> grind

theorem minus_lift (b m h : N M) (u : LocalPred M E) (p : 2≤d) :
    down (liftEvent b m h E) (volume (b*m) h) d =
      fun i => volume m h*spread b m h (down E (volume b h) d) i := by
  funext i
  unfold down
  rw [mass _ _ _ u,show no (liftEvent b m h E)=liftEvent b m h (no E) from rfl,
    mass _ _ _ (noD u),volume_eq,
    show volume m h*volume b h*d=volume m h*(volume b h*d) by grind,
    factor (enough (noD u) _ p)]
  unfold spread Charge.weight liftEvent
  split <;> grind

theorem cancel_cell (d : Inside g) (p : Inside f) (h : 0<k)
    (l : j<n) (e : ∀ i, i<n → g i=k*f i)
    (a : Cell (k*c) g x j) : Cell c f x j := by
  have q (t) (u : t≤n) : sigma t g=k*sigma t f :=
    (sigma_eq d (fnProd (inside_const k) p) (fun i b => e i (tll b u))).trans
      (sum_lmul _ p _)
  obtain ⟨r,s⟩ := a
  rw [q _ (le_of_lt l),show (x+1)*(k*c)=k*((x+1)*c) by grind] at r
  rw [q _ (Sle.mpr l),show x*(k*c)=k*(x*c) by grind] at s
  exact ⟨dropL h r,dropL h s⟩

end Mesh
end Kernel
end CDF
end MartinLR.Transfer
