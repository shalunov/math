import Directed.Slice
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

def Effective (u : Fn M) := ∀ o, Computes o u

theorem Effective.inside (e : Effective π) : Inside π := (e (Null M)).1

def cell (r l : N M) := cp (cp r l) 0

def row (k : N M) := lo (lo k)

def bank (i n : N M) := cell (cp i (S 1)) n

def half (x : N M) := lo (div2 x)

def phase (x : N M) := hi (div2 x)

def data (k x : N M) := if hi k = 0 then x else half x

def fuse (p b : N M) := if b = 0 then ev p else S (ev p)

theorem phase_cases (n : N M) : phase n = 0 ∨ phase n = 1 := by
  rcases parity n with ⟨j,rfl|rfl⟩ <;> simp [phase,div_even,div_odd]

theorem phase_bool (n : N M) : IU823FO.bool (phase n) = phase n := by
  rcases phase_cases n with h|h <;> rw [h] <;> simp

theorem fuse_parts (x : N M) : fuse (half x) (phase x) = x := by
  rcases parity x with ⟨j,rfl|rfl⟩ <;>
    simp only [half,phase,div_even,div_odd,lo_cp,hi_cp,fuse,ite_true,ite_eq_right nz]

theorem half_fuse (i b : N M) : half (fuse i b) = i := by
  unfold fuse
  split <;> simp [half,div_even,div_odd]

theorem phase_fuse (i b : N M) : phase (fuse i b) = IU823FO.bool b := by
  unfold fuse IU823FO.bool
  split <;> simp [phase,div_even,div_odd]

theorem cp_mono_left {a b : N M} (l : a ≤ b) (c : N M) : cp a c ≤ cp b c := by
  rcases l with h|h
  · rw [h];exact refl _
  exact .inr (cp_lt (by rw [comm a,comm b]; exact strictR _ h))

theorem cp_mono_right {a b : N M} (l : a ≤ b) (c : N M) : cp c a ≤ cp c b := by
  rcases l with h|h
  · rw [h];exact refl _
  exact .inr (cp_lt (strictR c h))

theorem lo_le (k : N M) : lo k ≤ k := by
  have t := cpL (lo k) (hi k)
  rwa [full_pair] at t

theorem hi_le (k : N M) : hi k ≤ k := by
  have t := cpR (lo k) (hi k)
  rwa [full_pair] at t

theorem row_le (k : N M) : row k ≤ k := ll (lo_le _) (lo_le _)

theorem saved_cell (k : N M) (h : hi k = 0) :
    cell (row k) (hi (lo k)) = k := by
  unfold cell row
  rw [full_pair,←h,full_pair]

theorem phase_pos (k : N M) (h : hi k ≠ 0) : IU823FO.cut (hi k) 1 < k := by
  have u : ∀ l : N M, l ≠ 0 → IU823FO.cut l 1 < l := by
    intro l a
    rcases casesN l with h|⟨i,e⟩
    · exact (a h).elim
    have v : S i = plus 1 i := by rw [comm,plus_one]
    rw [e,show IU823FO.cut (S i) 1 = i by rw [v,cut_plus]]
    exact next _
  exact tll (u _ h) (hi_le _)

theorem half_lt (a : N M) (l : phase a ≠ 0) : half a < a := by
  rcases parity a with ⟨j,rfl|rfl⟩
  · exact (l (by simp [phase,div_even])).elim
  rw [half,div_odd,lo_cp]
  exact ltS.mpr (leP _ _)

theorem half_le (a : N M) : half a ≤ a := by
  rcases parity a with ⟨j,rfl|rfl⟩
  · rw [half,div_even,lo_cp];exact leP _ _
  rw [half,div_odd,lo_cp];exact ll (leP _ _) (.inr (next _))

end Product

end Directed
