import Directed.Radix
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

variable {g : Arithmetic M} {D₀ : Design M}

variable {L : Real M → Fn M} {T₀ : Fn M → Fn M}

variable {h₀ p₀ a₀ b₀ c₀ : N M}

open RR.Internal.Cubical

theorem scale_times (x y m : N M) : stretch (times x y) m = times (stretch x m) y := by
  rw [←power_left,←power_left,Grid.chain]

theorem rank_lower (X : Real M) (n m : N M) :
    stretch (rank X n) m ≤ rank X (plus n m) := by
  apply D.ind (r:=fun i => stretch (rank X n) i ≤ rank X (plus n i)) _ _ _ m
  · let z := Num.norm (V.root M)
    exact (stretchD (Num.const _) z).le (rankD (RV.const _) ((Num.const _).add z))
  · rw [stretch_zero,p0];exact refl _
  intro i h
  rw [stretch_s,ps]
  exact ll (sum_mono h h) (rank_interval X _).1

def ceilingAt (X : Real M) (n a : N M) :=
  ∀ m, times (rank X m) n ≤ stretch a m

theorem ceilingAtD (a : RV A x) (b : Num A p) (c : Num A q) :
    D A (fun z => ceilingAt (x z) (p z) (q z)) := by
  apply D.allN
  let m := Num.norm (V.last A)
  exact (timesD (rankD a.up m) b.up).le (stretchD c.up m)

theorem ceiling_high (X : Real M) (n : N M) : ceilingAt X n n := by
  intro m
  have h := Grid.scaled_mono (.inr (rank_bound X m)) n
  rwa [power_left] at h

theorem ceiling_interval (q : times (S (rank X m)) n ≤ stretch a₀ m) : ceilingAt X n a₀ := by
  intro j
  apply cancel_stretch (n:=m)
  rw [scale_times,←stretch_assoc,comm j m,stretch_assoc]
  have l := rank_lower X j m
  rw [comm] at l
  have t := rank_grow X (next (rank X m)) j
  have e := stretch_mono j q
  rw [scale_times] at e
  exact ll (Grid.scaled_mono (ll l (.inr t)) n) e

theorem ceiling_scale (h : 0 < m) :
    ceilingAt X (times n m) (times a₀ m) ↔ ceilingAt X n a₀ := by
  constructor
  · intro p j
    have t := p j
    rw [Grid.chain,scale_times] at t
    exact (total _ _).resolve_right fun l => nlt t (product_strict l h)
  intro p j
  rw [Grid.chain,scale_times]
  exact Grid.scaled_mono (p j) _

def part (X : Real M) (n : N M) := minim (fun i => ceilingAt X n (S i))

theorem partD (a : RV A x) (b : Num A p) : Num A (fun z => part (x z) (p z)) :=
  minD (P:=fun z i => ceilingAt (x z) (p z) (S i))
    (ceilingAtD a.up b.up (Num.norm (V.last _)).s)

theorem part_min (X : Real M) (v : 0 < n) :
    Machine.Smallest (fun i => ceilingAt X n (S i)) (part X n) := by
  apply min_spec (P:=fun i => ceilingAt X n (S i))
    (fun a => ceilingAtD (RV.const X) (Num.const n) a.s)
  rcases casesN n with rfl|⟨m,rfl⟩
  · exact (ir _ v).elim
  exact ⟨m,ceiling_high _ _⟩

theorem part_lt (v : 0 < n) (h : 0 < i) :
    part X n < i ↔ ceilingAt X n i := by
  obtain ⟨a,b⟩ := part_min X v
  constructor
  · intro p j
    exact ll (a j) (stretch_mono _ (Sle.mpr p))
  intro p
  rcases casesN i with rfl|⟨m,rfl⟩
  · exact (ir _ h).elim
  exact ltS.mpr ((total _ _).resolve_right fun l => b _ l p)

theorem part_range (X : Real M) (v : 0 < n) : part X n < n :=
  (part_lt v v).mpr (ceiling_high _ _)

theorem part_spec (v : 0 < n) (h : Within n m i (rank X m)) : part X n = i := by
  have e : ceilingAt X n (S i) := ceiling_interval (.inr h.2)
  apply anti (ltS.mp ((part_lt v (ltS.mpr (zle _))).mpr e))
  apply (total _ _).resolve_right
  intro a
  exact nlt (((part_lt v (llt (zle _) a)).mp a) m) h.1

theorem part_refine (X : Real M) (v : 0 < n) (u : 0 < m) :
    times (part X n) m ≤ part X (times n m) ∧
    part X (times n m) < plus (times (part X n) m) m := by
  have t : 0 < times n m := tll v (grow u _)
  constructor
  · apply (total _ _).resolve_right
    intro h
    have p := (ceiling_scale u).mp ((part_lt t (llt (zle _) h)).mp h)
    rcases casesN (part X n) with e|⟨k,e⟩
    · rw [e,times0] at h;exact lt0 _ h
    have r : 0 < part X n := by rw [e];exact ltS.mpr (zle _)
    exact ir _ ((part_lt v r).mpr p)
  rw [←timesS]
  have r : 0 < S (part X n) := ltS.mpr (zle _)
  exact (part_lt t (tll r (grow u _))).mpr ((ceiling_scale u).mpr (part_min X v).1)

end Product

end Directed
