import Directed.DualTickets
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

namespace Observation
variable {F : Obs M} {μ : Real M → Real M → Real M} {w₀ : Fn M}
variable {E E₁ E₂ : Real M → Prop} {L : N M → Real M → Prop}
open FirstJump.Internal.Estimates
set_option maxHeartbeats 1600000
set_option maxRecDepth 4200

open Reading Predictor
variable {σ : Real M → Real M} {D₀ : FullClass M}
variable {K G₀ I I₀ : M.obj} {v v₀ : Γ → M.obj}

namespace Game
variable {a₀ b₀ : Γ → Fn M} {r : Γ → N M}
open scoped FirstJump.Transfer.Internal MartinLR.Grid
open MartinLR.Grid RR.Internal.Cubical
open FirstJump.Transfer.Internal (plus_eq)
variable {a₁ b₁ c₁ d₁ u v w₁ : N M} {f₁ g₁ : Fn M} {U₀ : N M → Prop}
set_option maxHeartbeats 2300000
set_option maxRecDepth 4900

def stopAt (k : N M) (f : Fn M) (s i : N M) := S i = pow k ∨ s < sigma (S i) f

def place (k : N M) (f : Fn M) (s : N M) := minim (stopAt k f s)

theorem stopD (k : Num A p) (h : FnV A a₀) (s : Num A q) (i : Num A r) :
    D A (fun z => stopAt (p z) (a₀ z) (q z) (r z)) :=
  (i.s.eq (stretchD (Num.const 1) k)).or (s.lt (sigmaD i.s h))

theorem placeD (k : Num A p) (h : FnV A a₀) (s : Num A q) :
    Num A (fun z => place (p z) (a₀ z) (q z)) :=
  minD (P:=fun z => stopAt (p z) (a₀ z) (q z))
    (stopD k.up h.up s.up (Num.norm (V.last A)))

theorem place_spec (h : Inside f) (k s : N M) :
    Machine.Smallest (stopAt k f s) (place k f s) ∧ place k f s < pow k := by
  have a : ∃ i, S i = pow k := by
    rcases casesN (pow k) with e|⟨i,l⟩
    · exact (ne_of_lt (pow_pos k) e.symm).elim
    exact ⟨i,l.symm⟩
  obtain ⟨i,l⟩ := a
  have t := min_spec (P:=stopAt k f s) (fun i =>
    stopD (Num.const k) (FnV.fixed h) (Num.const s) i) ⟨i,.inl l⟩
  have b : place k f s ≤ i := (total _ _).resolve_right (fun q => t.2 i q (.inl l))
  exact ⟨t,llt b (l ▸ next i)⟩

theorem place_mono (h : Inside f) (k : N M) (e : s ≤ t) :
    place k f s ≤ place k f t := by
  apply (total _ _).resolve_right
  intro a
  apply (place_spec h k s).1.2 _ a
  exact (place_spec h k t).1.1.imp id (llt e)

theorem place_hit (h : Inside f) (u : i < pow k) (v : j < f i) :
    place k f (plus (sigma i f) j) = i := by
  obtain ⟨p,_⟩ := place_spec h k (plus (sigma i f) j)
  apply anti
  · apply (total _ _).resolve_right
    intro a
    apply p.2 i a
    exact .inr (by rw [sigmaS h]; exact strictR _ v)
  apply (total _ _).resolve_right
  intro a
  rcases p.1 with e|e
  · have b := Sle.mpr a
    rw [e] at b
    exact nlt b u
  exact nlt (ll (Binary.running h (Sle.mpr a)) (leP _ _)) e

def allocation (k m : N M) (f : Fn M) (x : Real M) :=
  atom k (place k f (rank x m))

theorem allocationD {y₀ : Γ → Real M}
    (k : Num A p) (m : Num A q) (h : FnV A a₀) (x : RV A y₀) :
    RV A (fun z => allocation (p z) (q z) (a₀ z) (y₀ z)) :=
  atomD k (placeD k h (rankD x m))

theorem allocationL (k m : N M) (f : Fn M) (X Y : Real M) (h : Agree X Y m) :
    allocation k m f X = allocation k m f Y := by
  unfold allocation
  rw [rank_agree h]

end Game

end Observation

end Directed
