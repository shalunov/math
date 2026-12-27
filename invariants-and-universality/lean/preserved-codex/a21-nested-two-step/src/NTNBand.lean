import NTNWindow

/-! Two successive substitutions on the alphabet after the first birth.
The first quotient is a free two-point action on each pair. The next
substitution is over the individual members of each first class. -/
noncomputable section
open Function Equiv
namespace ToralAbC.Nested
open Symbolic Feldman Refinement

structure Sizes where
  D : ℕ
  U : ℕ
  V : ℕ
  K : ℕ
  B : ℕ
  stripes : 4 ≤ D
  even : Even D
  repeats : 0 < U
  many : 8 ≤ V
  seeds : 0 < K
  labels : 0 < B

namespace Sizes
variable (S : Sizes)
abbrev J := S.D*S.U
abbrev old := 2*S.V
abbrev OldClass := Fin 2 × Fin S.V
abbrev Letter := S.OldClass × Fin S.old
abbrev Key := Fin 2 × Fin S.K
abbrev M := 2*(S.K*(S.J*(2*4)))
abbrev X := S.V ^ digits S.M
abbrev N := 2*((2*S.K*S.B)*(S.J*(2*(4*S.X))))
abbrev Y := S.old ^ digits S.N
abbrev L := 4*S.X*S.Y
abbrev ix (t : ℕ) := Fin (4*S.X) × Fin (S.Y*t)
abbrev time (t : ℕ) := Fin (S.L*t)

theorem Jpos : 0 < S.J := Nat.mul_pos (lt_of_lt_of_le (by decide) S.stripes) S.repeats
theorem Vpos : 0 < S.V := lt_of_lt_of_le (by decide) S.many
theorem Xpos : 0 < S.X := pow_pos S.Vpos _
theorem Ypos : 0 < S.Y := pow_pos (Nat.mul_pos (by decide) S.Vpos) _
theorem Lpos : 0 < S.L := Nat.mul_pos (Nat.mul_pos (by decide) S.Xpos) S.Ypos

def splitTime (t : ℕ) : S.time t ≃ S.ix t :=
  (finCongr (mul_assoc (4*S.X) S.Y t)).trans finProdFinEquiv.symm

theorem split_rev {t : ℕ} (i : S.time t) :
    (S.splitTime t i.rev).1 = (S.splitTime t i).1.rev := by
  obtain ⟨⟨a,b⟩,rfl⟩ := (S.splitTime t).symm.surjective i
  simp only [splitTime,Equiv.trans_apply,symm_trans_apply,finCongr_apply,finCongr_symm,
    ← Fin.cast_rev,Fin.cast_cast,Fin.cast_refl,id_eq,symm_symm,Feldman.rev_pair,Equiv.symm_apply_apply]

def stripe (j : Fin S.J) := j.divNat
def turn (b : Fin 2) : Bool := decide (b.val = 1)
def flip (x : S.OldClass) : S.OldClass := (x.1.rev,x.2)
def flipKey (a : S.Key) : S.Key := (a.1.rev,a.2)

def coarseRank (u : Fin 2) (a : Fin S.K) (j : Fin S.J) (b : Fin 2) (k : Fin 4) : Fin S.M :=
  finProdFinEquiv (u,finProdFinEquiv (a,finProdFinEquiv (j,finProdFinEquiv (b,k))))

def fineRank (u : Fin 2) (a : S.Key) (y : Fin S.B) (j : Fin S.J) (b : Fin 2)
    (i : Fin (4*S.X)) : Fin S.N :=
  finProdFinEquiv (u,finProdFinEquiv (finProdFinEquiv (finProdFinEquiv a,y),
    finProdFinEquiv (j,finProdFinEquiv (b,i))))

theorem coarse_fresh {u v : Fin 2} {a c : Fin S.K} {j j' : Fin S.J} {b b' : Fin 2}
    {k k' : Fin 4} (h : S.coarseRank u a j b k = S.coarseRank v c j' b' k') :
    u = v ∧ a = c ∧ j = j' ∧ b = b' ∧ k = k' := by
  simpa only [coarseRank,Equiv.apply_eq_iff_eq,Prod.mk.injEq] using h

theorem fine_fresh {u v : Fin 2} {a c : S.Key} {y z : Fin S.B} {j j' : Fin S.J} {b b' : Fin 2}
    {i i' : Fin (4*S.X)} (h : S.fineRank u a y j b i = S.fineRank v c z j' b' i') :
    u = v ∧ ((a = c ∧ y = z) ∧ j = j' ∧ b = b' ∧ i = i') := by
  simpa only [fineRank,Equiv.apply_eq_iff_eq,Prod.mk.injEq] using h

def plain (u : Fin 2) (a : Fin S.K) (j : Fin S.J) (b : Fin 2) (i : Fin (4*S.X)) :
    S.OldClass :=
  (tuple (h := 2) (S.stripe j).val i.divNat,
    pattern (s := S.V) (T := 1) (S.coarseRank u a j b i.divNat)
      (i.modNat.cast (mul_one S.X).symm))

def coarse (u : Fin 2) (a : S.Key) (j : Fin S.J) (b : Fin 2) (i : Fin (4*S.X)) : S.OldClass :=
  if turn a.1 then S.flip (S.plain u a.2 j.rev b.rev i.rev)
  else S.plain u a.2 j b i

def lower {t : ℕ} (u : Fin 2) (a : S.Key) (y : Fin S.B) (j : Fin S.J) (b : Fin 2)
    (i : S.ix t) : S.Letter :=
  (S.coarse u a j b i.1,pattern (s := S.old) (T := t) (S.fineRank u a y j b i.1) i.2)

def band {t : ℕ} (u : Fin 2) (a : S.Key) (y : Fin S.B) (j : Fin S.J) (b : Fin 2)
    (i : S.time t) := S.lower (t := t) u a y j b (S.splitTime t i)

theorem flip_flip (x : S.OldClass) : S.flip (S.flip x) = x := by simp [flip]
theorem skew_coarse (u : Fin 2) (a : S.Key) (j : Fin S.J) (b : Fin 2) (i : Fin (4*S.X)) :
    S.coarse u (S.flipKey a) j b i = S.flip (S.coarse u a j.rev b.rev i.rev) := by
  obtain ⟨f,a⟩ := a
  fin_cases f <;> simp [coarse,flipKey,turn,flip_flip]

theorem band_skew {t : ℕ} (u : Fin 2) (a : S.Key) (y z : Fin S.B) (j : Fin S.J) (b : Fin 2)
    (i : S.time t) :
    (S.band u (S.flipKey a) y j b i).1 = S.flip (S.band u a z j.rev b.rev i.rev).1 := by
  simp only [band,lower,skew_coarse,split_rev]

end Sizes
end ToralAbC.Nested
