import NTNBand

/-! Marginal and joint laws for the signed first substitution and the
individual-word refinement, at arbitrary positive final repetitions. -/
noncomputable section
open Equiv Function
namespace ToralAbC.Nested.Sizes
open Symbolic Feldman Refinement
variable (S : Sizes)

def liftFlip : Perm S.OldClass := prodCongr Fin.revPerm (Equiv.refl _)

def point (k : Fin 4) (x : Fin S.X) := finProdFinEquiv (k,x)
theorem digit (u : Fin 2) (a : Fin S.K) (j : Fin S.J) (b : Fin 2) (k : Fin 4) (x : Fin S.X) :
    S.plain u a j b (S.point k x) =
      (tuple (h := 2) (S.stripe j).val k,pattern (S.coarseRank u a j b k)
        (s := S.V) (T := 1) (x.cast (mul_one S.X).symm)) := by
  have h₁ : (S.point k x).divNat = k :=
    congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (k,x))
  have h₂ : (S.point k x).modNat = x :=
    congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (k,x))
  rw [plain,h₁,h₂]

theorem plain_flat (u : Fin 2) (a : Fin S.K) (j : Fin S.J) (b : Fin 2) :
    Flat (S.plain u a j b) := by
  let p := finProdFinEquiv (m := 4) (n := S.X)
  suffices hh : Flat (fun z : Fin 4 × Fin S.X => S.plain u a j b (S.point z.1 z.2)) by
    simpa only [p,point,Prod.mk.eta,Equiv.apply_symm_apply] using hh.reindex p.symm
  simp_rw [digit]
  refine flat_refine (X := Fin S.X)
    (g := fun k x => pattern (s := S.V) (T := 1) (S.coarseRank u a j b k)
      (x.cast (mul_one S.X).symm)) (tuple_flat (h := 2) (S.stripe j).val) ?_
  intro i
  exact (marginal (s := S.V) (T := 1) (S.coarseRank u a j b i)).reindex
    (finCongr (mul_one S.X).symm)

theorem plain_pair (u : Fin 2) (a : Fin S.K) {j l : Fin S.J} (b : Fin 2)
    (hp : (S.stripe j).val%2 ≠ (S.stripe l).val%2) :
    Flat fun i => (S.plain u a j b i,S.plain u a l b i) := by
  let p := finProdFinEquiv (m := 4) (n := S.X)
  suffices hh : Flat (fun z : Fin 4 × Fin S.X =>
      (S.plain u a j b (S.point z.1 z.2), S.plain u a l b (S.point z.1 z.2))) by
    simpa only [p,point,Prod.mk.eta,Equiv.apply_symm_apply] using hh.reindex p.symm
  simp_rw [digit]
  refine refine_pair (X := Fin S.X)
    (u := fun k x => pattern (s := S.V) (T := 1) (S.coarseRank u a j b k)
      (x.cast (mul_one S.X).symm))
    (v := fun k x => pattern (s := S.V) (T := 1) (S.coarseRank u a l b k)
      (x.cast (mul_one S.X).symm)) (tuple_joint (h := 2) hp) ?_
  intro k
  have h : S.coarseRank u a j b k ≠ S.coarseRank u a l b k := by
    intro he
    exact hp (congrArg (fun i => (S.stripe i).val%2) (S.coarse_fresh he).2.2.1)
  exact (joint (s := S.V) (T := 1) h).reindex (finCongr (mul_one S.X).symm)

theorem stripe_rev (j : Fin S.J) : S.stripe j.rev = (S.stripe j).rev :=
  Fin.ext (reverse_digit (m := S.D) (n := S.U) j).1

theorem coarse_flat (u : Fin 2) (a : S.Key) (j : Fin S.J) (b : Fin 2) :
    Flat (S.coarse u a j b) := by
  unfold coarse
  split_ifs
  · exact ((S.plain_flat u a.2 j.rev b.rev).reindex Fin.revPerm).rename S.liftFlip
  · exact S.plain_flat u a.2 j b

theorem coarse_pair (u : Fin 2) (a : S.Key) {j l : Fin S.J} (b : Fin 2)
    (hp : (S.stripe j).val%2 ≠ (S.stripe l).val%2) :
    Flat fun i => (S.coarse u a j b i,S.coarse u a l b i) := by
  unfold coarse
  split_ifs
  · have h : (S.stripe j.rev).val%2 ≠ (S.stripe l.rev).val%2 := by
      rw [stripe_rev,stripe_rev]
      exact Expansion.order_parity S.even hp true
    exact ((S.plain_pair u a.2 b.rev h).reindex Fin.revPerm).rename
      (prodCongr S.liftFlip S.liftFlip)
  · exact S.plain_pair u a.2 b hp

theorem band_flat (t : ℕ) (u : Fin 2) (a : S.Key) (y : Fin S.B) (j : Fin S.J) (b : Fin 2) :
    Flat (S.band (t := t) u a y j b) := by
  have hh : Flat (S.lower (t := t) u a y j b) := by
    refine flat_refine (X := Fin (S.Y*t))
      (g := fun i => pattern (s := S.old) (T := t) (S.fineRank u a y j b i))
      (S.coarse_flat u a j b) ?_
    intro i
    exact marginal (s := S.old) (T := t) _
  exact hh.reindex (S.splitTime t)

theorem band_pair (t : ℕ) (u : Fin 2) (a : S.Key) (y : Fin S.B) {j l : Fin S.J} (b : Fin 2)
    (hp : (S.stripe j).val%2 ≠ (S.stripe l).val%2) :
    Flat fun i : S.time t => (S.band u a y j b i,S.band u a y l b i) := by
  have hh : Flat fun i : S.ix t => (S.lower u a y j b i,S.lower u a y l b i) := by
    refine refine_pair (X := Fin (S.Y*t))
      (u := fun i => pattern (s := S.old) (T := t) (S.fineRank u a y j b i))
      (v := fun i => pattern (s := S.old) (T := t) (S.fineRank u a y l b i))
      (S.coarse_pair u a b hp) ?_
    intro i
    apply Feldman.joint (s := S.old) (T := t)
    intro he
    exact hp (congrArg (fun z => (S.stripe z).val%2) (S.fine_fresh he).2.2.1)
  exact hh.reindex (S.splitTime t)

theorem span_dvd (v m : ℕ) : v^2 ∣ v ^ digits m :=
  pow_dvd_pow _ (by unfold digits;omega)

theorem square_dvd : (S.old*S.old)^2 ∣ S.L := by
  unfold L
  rw [mul_pow]
  apply Nat.mul_dvd_mul _ (span_dvd _ _)
  change (2*S.V)^2 ∣ 4*S.X
  rw [mul_pow]
  exact Nat.mul_dvd_mul (dvd_refl _) (span_dvd _ _)

end ToralAbC.Nested.Sizes
