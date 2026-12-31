import Directed.Records
import FirstJump.Scalar.Internal.Minimum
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

theorem factorPC (x : Computes o a) (y : Computes o b) :
    Computes o (fun i => times (a i) (b i)) :=
  loop (s:=fun i _ v => plus v (b i)) x (kon 0) (ident.right.right.add (y.ap ident.left))

theorem rank_bit (X : Real M) (n : N M) : phase (rank X (S n)) = bit X n := by
  rw [rank_next,appendBit,phase]
  rcases bit_cases X n with h|h
  · rw [h,ite_eq_left rfl,div_even,hi_cp]
  rw [h,ite_eq_right nz,div_odd,hi_cp]

theorem rank_raise (r : NonDyadic X) (n : N M) :
    ∃ i, stretch (rank X n) i < rank X (plus n i) := by
  obtain ⟨j,l,v⟩ := (r n).2
  obtain ⟨k,rfl⟩ := apart l
  refine ⟨S k,?_⟩
  rw [stretch_s,ps,rank_next,appendBit,v,ite_eq_right nz]
  exact ltS.mpr (sum_mono (rank_lower _ _ _) (rank_lower _ _ _))

theorem rank_drop (r : NonDyadic X) (n : N M) :
    ∃ i, S (rank X (plus n i)) < stretch (S (rank X n)) i := by
  obtain ⟨j,l,v⟩ := (r n).1
  obtain ⟨k,rfl⟩ := apart l
  refine ⟨S k,?_⟩
  rw [stretch_s,ps,rank_next,appendBit,v,ite_eq_left rfl]
  exact evlt (rank_grow X (next _) _)

theorem strict_lower (r : NonDyadic X) (l : 0 < n) (h : ceilingAt X n i) (m : N M) :
    times (rank X m) n < stretch i m := by
  obtain ⟨j,t⟩ := rank_raise r m
  have q := h (plus m j)
  rw [stretch_assoc] at q
  apply (split_lt _ _).resolve_right
  intro y
  have b := stretch_mono j y
  rw [scale_times] at b
  exact nlt (ll q b) (product_strict t l)

def HitsBoundary (X : Real M) (n i : N M) :=
  ∀ m, times (rank X m) n < stretch i m ∧ stretch i m ≤ times (S (rank X m)) n

theorem bracket_unique (p : times a₀ n < h₀) (q : h₀ ≤ times (S a₀) n)
    (v : times b₀ n < h₀) (t : h₀ ≤ times (S b₀) n) : a₀ = b₀ :=
  anti ((total _ _).resolve_right fun e => nlt (ll t (Grid.scaled_mono (Sle.mpr e) n)) p)
    ((total _ _).resolve_right fun e => nlt (ll q (Grid.scaled_mono (Sle.mpr e) n)) v)

theorem boundary_computable (p : HitsBoundary X n i) (Y : Real M) : TLe X Y := by
  let E := fun m a => times a n < stretch i m ∧ stretch i m ≤ times (S a) n
  have h : Check (bit Y) (fun z => E (lo z) (hi z)) :=
    (Check.lt (factorPC ident.right (kon n)) (shiftPC (kon i) ident.left)).both
      (Check.le (shiftPC (kon i) ident.left) (factorPC ident.right.succ (kon n)))
  obtain ⟨f,d,u⟩ := choose_check (P:=E) h (fun m => ⟨rank X m,p m⟩)
  have z : Computes (bit Y) (rank X) :=
    d.cong (fun m => bracket_unique (u m).1 (u m).2 (p m).1 (p m).2)
  exact (((compDiv (bit Y)).ap (z.ap ident.succ)).right).cong (rank_bit X)

theorem avoids_boundary (r : MartinLof P X) (v : 0 < n) (p : ceilingAt X n i) :
    ∃ m, times (S (rank X m)) n < stretch i m := by
  apply Classical.byContradiction
  intro h
  apply random_not_le r
  apply boundary_computable (n:=n) (i:=i)
  exact fun m => ⟨strict_lower (random_nondyadic r) v p m,
    (total _ _).resolve_right fun l => h ⟨m,l⟩⟩

end Product

end Directed
