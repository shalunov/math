import Directed.Divisible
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
open FirstJump.Scalar.Internal (NonDyadic random_nondyadic rankPC)

/-- Read the rank from a fixed mixed prefix. The second coordinate
is the quotient of the mixed volume by the dyadic volume. -/
def Unpack (g : Arithmetic M) (f : Fn M) (m z : N M) :=
  volume g (place 0 m) = stretch (hi z) m ∧
  times (lo z) (hi z) ≤ numeral g f (place 0 m) ∧
  numeral g f (place 0 m) < times (S (lo z)) (hi z)

theorem unpack_iff (g : Arithmetic M) (r : NonDyadic X) (m z : N M) :
    Unpack g (expand g X) m z ↔
    volume g (place 0 m) = stretch (hi z) m ∧ lo z = rank X m := by
  suffices ∀ h : volume g (place 0 m) = stretch (hi z) m,
      (times (lo z) (hi z) ≤ numeral g (expand g X) (place 0 m) ∧
      numeral g (expand g X) (place 0 m) < times (S (lo z)) (hi z)) ↔ lo z = rank X m from
    ⟨fun p => ⟨p.1,(this p.1).mp p.2⟩,fun p => ⟨p.1,(this p.1).mpr p.2⟩⟩
  intro h
  have v : 0 < hi z := by
    have a := volume_pos g (place 0 m)
    rcases casesN (hi z) with b|⟨k,b⟩
    · rw [h,b,zero_stretch] at a;exact (ir _ a).elim
    rw [b];exact ltS.mpr (zle _)
  rw [←power_left] at h
  have p := part_refine X (pow_pos m) v
  rw [←timesS,←h,binary_part r] at p
  rw [expand_numeral]
  constructor
  · intro a
    exact anti ((total _ _).resolve_right fun e => nlt (ll (Grid.scaled_mono (Sle.mpr e) _) a.1) p.2)
      ((total _ _).resolve_right fun e => nlt (ll (Grid.scaled_mono (Sle.mpr e) _) p.1) a.2)
  intro a
  rw [a];exact p

theorem unpackPC (g : Arithmetic M) (u : Computes o x₀) :
    Check o (fun i => Unpack g x₀ (lo i) (hi i)) := by
  have p : Computes o (fun i => place 0 (lo i)) := (kon 0).pair ident.left.succ
  exact (Check.eq (volumePC g p) (shiftPC ident.right.right ident.left)).both
    ((Check.le (factorPC ident.right.left ident.right.right) (numeralPC g u p)).both
    (Check.lt (numeralPC g u p) (factorPC ident.right.left.succ ident.right.right)))

theorem reversePC (g : Arithmetic M) (r : NonDyadic X) (u : Computes o (expand g X)) :
    Computes o (bit X) := by
  have v (m : N M) : ∃ z, Unpack g (expand g X) m z := by
    obtain ⟨t,h⟩ := at_place g m
    refine ⟨cp (rank X m) t,(unpack_iff g r _ _).mpr ?_⟩
    rw [lo_cp,hi_cp]
    exact ⟨h,rfl⟩
  obtain ⟨f,d,a⟩ := choose_check (unpackPC g u) v
  have z : Computes o (rank X) :=
    d.left.cong (fun m => ((unpack_iff g r _ _).mp (a m)).2)
  exact (((compDiv o).ap (z.ap ident.succ)).right).cong (rank_bit X)

theorem reverse_le (g : Arithmetic M) (r : NonDyadic X) :
    TLe X (name g.project (expand g X)) :=
  reversePC g r (enter g.projectPC (expand_inside g X))

theorem encoded_degree (g : Arithmetic M) (h : MartinLof P X) :
    degree (name g.project (expand g X)) = degree X :=
  (degree_eq _ _).mpr ⟨forward_le g h,reverse_le g (random_nondyadic h)⟩

end Product

end Directed
