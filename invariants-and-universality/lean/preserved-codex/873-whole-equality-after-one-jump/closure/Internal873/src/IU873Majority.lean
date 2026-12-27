import IU873Inverse
/-! The exact finite majority comparison. Every set being counted is an
actual cylinder test. The obstruction conclusion is unconditional on
convergence of any of the likelihood ratios. -/
open IU16410 IU823FO IU821FO Classical
noncomputable section
namespace IU873.Machine
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 6500000
set_option maxRecDepth 4800
variable {o : Fn M} {a b c d e f g : Fn M}
variable {Γ : Type u} {A : Ctx M Γ} {i j k t v w : Γ → N M} {x : Γ → Real M}


def Spill (B r W : Real M) (p τ n m : N M) (a : Real M) :=
  matchesAt B r p τ n m a ∧ stage W 0 m a

def spillCount (B r W : Real M) (p τ n m : N M) := size (Spill B r W p τ n m) m

theorem spillR (B r W : Real M) (p τ n m : N M) : Region M (Spill B r W p τ n m) :=
  fun v => (matchesD _ _ _ _ _ (Num.const _) v).and (stageR _ _ _ v)

theorem add_strict {a b c : N M} (e : plus a b < plus a c) : b < c :=
  (split_lt b c).resolve_right fun t => nlt (monoR _ t) e

theorem majority_one {a b w : N M} (l : plus w w < plus a b) (h : b ≤ w) :
    plus a b < plus a a := by
  have g : plus b b < plus a b := llt (sum_mono h h) l
  rw [comm a b] at g
  exact strictR _ (add_strict g)

variable {B s r W C : Real M} {G : M.obj} {p q τ u k i n m : N M}

theorem majority_at (l : i < m) (small : plus (spillCount B r W p τ n m)
    (spillCount B r W p τ n m) < totalCount B r p τ n m)
    (cover : ∀ a, matchesAt B r p τ n m a → stage W 0 m a ∨ bit a i = bit s i) :
    (if totalCount B r p τ n m < plus (yesCount B r p τ n m i) (yesCount B r p τ n m i)
      then (1 : N M) else 0) = bit s i := by
  let P := matchesAt B r p τ n m
  let Y := yes B r p τ n m i
  let N := fun a => P a ∧ ¬Y a
  have reg : Region M N :=
    fun v => (matchesD _ _ _ _ _ (Num.const _) v).and ((yesR _ _ _ _ _ _ _) v).neg
  have eq : totalCount B r p τ n m = plus (yesCount B r p τ n m i) (size N m) := by
    apply size_add (T:=P) (yesR _ _ _ _ _ _ _) reg (yesL _ _ _ _ _ _ _)
      (fun _ x y => y.2 x)
    intro a
    exact ⟨fun h => if v : Y a then .inl v else .inr ⟨h,v⟩,fun t => t.elim And.left And.left⟩
  by_cases h : bit s i = 1
  · have g : size N m ≤ spillCount B r W p τ n m := by
      apply size_mono reg (spillR _ _ _ _ _ _ _)
      exact fun a t => ⟨t.1,(cover a t.1).resolve_right
        (fun v => t.2 ⟨t.1,l,v.trans h⟩)⟩
    rw [eq] at small ⊢
    rw [ite_eq_left (majority_one small g),h]
  have g : yesCount B r p τ n m i ≤ spillCount B r W p τ n m := by
    apply size_mono (yesR _ _ _ _ _ _ _) (spillR _ _ _ _ _ _ _)
    exact fun a t => ⟨t.1,(cover a t.1).resolve_right
      (fun v => h (v.symm.trans t.2.2))⟩
  rw [ite_eq_right (nlt (.inr (llt (sum_mono g g) small)))]
  exact (ite_eq_right (fun v => h (bit_one.mpr v))).symm

/-- A leak is an observed finite excess. Twice the mass of the observed
outside portion exceeds u · 2^(-k-n). -/
def Leak (B r W : Real M) (p τ u k n : N M) :=
  ∃ m, n ≤ m ∧
    stretch u m < stretch (plus (spillCount B r W p τ n m)
      (spillCount B r W p τ n m)) (plus n k)

theorem leak_of_bad_vote (g : Borel G C) (c : Recovers B G p q s r)
    (d : PieceDomain B G p q W) (τ u k N₀ : N M) (h : Crosses B r p τ u k N₀)
    (i : N M) :
    ∃ j, ∀ n, j ≤ n → vote B r p τ u k N₀ i n ≠ bit s i →
      Leak B r W p τ u k (plus N₀ n) := by
  obtain ⟨v,t⟩ := inverse_window g c d i
  refine ⟨plus v (S i),fun n l bad => ?_⟩
  let x := plus N₀ n
  let m := startStage B r p τ u k x
  have a : Passed B r p τ u k x m := ((first_crossing h).2 n).1
  have j : v ≤ x := ll (leP _ _) (ll l (leQ _ _))
  have w : i < m := tll (next _) (ll (leQ _ _) (ll l (ll (leQ _ _) a.1)))
  have cover (z) (b : matchesAt B r p τ x m z) : stage W 0 m z ∨ bit z i = bit s i :=
    (t x j z ((matches_union _ _ _ _ _ _).mpr ⟨m,b⟩).2).imp_left
      (stage_mono (ll j a.1) _)
  have large : totalCount B r p τ x m ≤ plus (spillCount B r W p τ x m)
      (spillCount B r W p τ x m) :=
    (total _ _).resolve_right fun e => bad (majority_at w e cover)
  exact ⟨m,a.1,tll a.2 (stretch_mono _ large)⟩

theorem chart_obstruction (g : Borel G C) (c : Recovers B G p q s r)
    (d : PieceDomain B G p q W) (bad : ¬ TLe s (jump (join B r)))
    (τ u k N₀ : N M) (h : Crosses B r p τ u k N₀) (b : N M) :
    ∃ n, b ≤ n ∧ Leak B r W p τ u k n := by
  apply byContradiction
  intro t
  apply bad
  apply vote_limit h
  intro i
  obtain ⟨j,v⟩ := leak_of_bad_vote g c d τ u k N₀ h i
  refine ⟨plus j b,fun n l => byContradiction fun e => t ⟨plus N₀ n,
    ll (leQ _ _) (ll l (leQ _ _)),v n (ll (leP _ _) l) e⟩⟩

end IU873.Machine
