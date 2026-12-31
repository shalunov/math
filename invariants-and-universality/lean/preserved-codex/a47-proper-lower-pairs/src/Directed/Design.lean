import Directed.Spectrum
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

/-- Fixed low-level coding data. main and unroll are numerical
programs for the digit multiplication and the digits-to-bits conversion.
bits is the bits-to-digits program. No spectrum or recovery condition
is part of this data. -/
structure Design (M : Model.{u}) where
  prime : Fn M
  sampler : Fn M
  main : N M
  unroll : N M
  bits : N M

structure Seed (M : Model.{u}) where
  base : Real M
  label : Real M
  chart : Real M

def Seed.tuple (s : Seed M) := join s.base (join s.label s.chart)

theorem tuple_inj {a b : Seed M} (h : a.tuple = b.tuple) : a = b := by
  cases a; cases b
  obtain ⟨rfl,d⟩ := join_inj h
  obtain ⟨rfl,rfl⟩ := join_inj d
  rfl

/-- Prime pair cp n l asks the nth question, repeated at all l.
Pair j is placed after all digit positions through j. -/
def ask (s : Seed M) (j : N M) :=
  if lo j ≤ j then bit s.tuple (lo j) else bit s.base 0

theorem asks (s : Seed M) (n l : N M) : ask s (cp n l) = bit s.tuple n := by
  rw [ask,lo_cp,ite_eq_left (cpL _ _)]

theorem repeats (s : Seed M) (n k : N M) :
    ∃ j, k ≤ j ∧ n ≤ j ∧ ask s j = bit s.tuple n :=
  ⟨cp n k,cpR _ _,cpL _ _,asks _ _ _⟩

theorem bit_cases (X : Real M) (n : N M) : bit X n = 0 ∨ bit X n = 1 := by
  unfold bit
  split <;> simp

variable (D₀ : Design M)

def Seen (P R X W : Real M) (j b : N M) :=
  Spec P R X W (D₀.prime (cp j b)) (D₀.sampler (cp j b))

def Tagged (P R X W : Real M) (s : Seed M) :=
  ∀ j b, b = 0 ∨ b = 1 → (Seen D₀ P R X W j b ↔ ask s j = b)

variable {D₀ : Design M} {a₀ b₀ : Seed M}

theorem Tagged.rigid (u : Tagged D₀ P R X W a₀) (v : Tagged D₀ P Z U V b₀)
    (m : TLe R Z) (l : TLe X U) (r : TLe W V) : a₀ = b₀ := by
  apply tuple_inj
  apply Real.by_bit
  intro n
  have d := bit_cases a₀.tuple n
  have c := (u (cp n 0) _ d).mpr (asks _ _ _)
  have t := (v (cp n 0) _ d).mp (spec_mono m l r c)
  exact t.symm.trans (asks _ _ _)

namespace Design
variable (d : Design M) (s : Seed M)
def root := Program.readout s.label d.unroll
def right := Program.readout s.tuple d.main
def Valid :=
  Finite.Implements s.label d.unroll (bit (d.root s)) ∧
  Finite.Implements (d.root s) d.bits (bit s.label) ∧
  Finite.Implements s.tuple d.main (bit (d.right s))
def leftAt (s : Seed M) (i : N M) := join s.base (perm s.label s.chart i)
def rightAt (j : N M) := join s.base (perm s.label (d.right s) j)
end Design

/-- The root strictness used for record decoding follows from the
checked jump-random representative, at every sufficiently high input. -/
def High (J : Real M → M.obj) (P C : Real M) :=
  TLe P C ∧ ∀ X, TLe C X → ∃ Z, MartinLof (jump X) Z ∧ J X = degree (join P Z)

theorem high_exists {L : Real M → M.obj} (ad : AD M) (f : MapsDegrees M H)
    (v : doubleBound L) (h : translated (pull M H) P) (A₀ : Real M) :
    ∃ C, TLe A₀ C ∧ High (composed M H L) P C := by
  obtain ⟨b,t⟩ := printed_roots ad f v h
  exact ⟨join A₀ (join P b),join_l _ _,(join_l _ _).trans (join_r _ _),
    fun x g => t x (((join_r _ _).trans (join_r _ _)).trans g)⟩

theorem High.omits (h : High J P C) (l : TLe C X) (r : J X = degree (join P R)) :
    ¬TLe R X := by
  obtain ⟨Z,w,e⟩ := h.2 X l
  intro g
  have v := ((degree_eq _ _).mp (e.symm.trans r)).1
  exact random_not_le w ((((join_r _ _).trans v).trans (join_le (h.1.trans l) g)).trans
    (le_jump _))

def Edge (J : Real M → M.obj) (C R X W : Real M) :=
  inFiber J C R (join X W) X ∧ inFiber J C R (join X W) W ∧ degree X ≠ degree W

theorem Edge.change (e : Edge J C R X W) (g : DegreeMap J)
    (a : degree X = degree U) (b : degree W = degree V) : Edge J C R U V := by
  obtain ⟨⟨u,l,t⟩,⟨v,m,z⟩,n⟩ := e
  refine ⟨⟨u.trans ((degree_eq _ _).mp a).1, (g.2.2 _ _ a).symm.trans l,?_⟩,
    ⟨v.trans ((degree_eq _ _).mp b).1, (g.2.2 _ _ b).symm.trans m,?_⟩,?_⟩
  · exact (join_eq_degree a.symm rfl).trans (t.trans (join_eq_degree a b))
  · exact (join_eq_degree b.symm rfl).trans (z.trans (join_eq_degree a b))
  exact fun d => n (a.trans (d.trans b.symm))
end Directed
