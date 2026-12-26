module
public import IUGroupEventual

/-!
## Bounding the index of the centralizer of the monolith

The pair numbered zero is used in the *outermost* commutator. This order
gives each fixed pair a bounded depth, independent of the length of the
finite construction in a particular coordinate.
-/

@[expose] public section

namespace IU.Root.Ch17.JointGroups.Boundary

open scoped commutatorElement
open Subgroup Filter

universe u

variable {G : Type u} [Group G]

/-- Every nonidentity element normally generates a subgroup containing the
monolith. Thus some conjugate fails to commute with the given element. -/
private theorem some_conjugate {d x : G}
    (hd : d ∉ centralizer (↑(monolith G) : Set G)) (hx : x ≠ 1) :
    ∃ g : G, ⁅g * x * g⁻¹, d⁆ ≠ 1 := by
  by_contra! h
  let K := centralizer ({d} : Set G)
  have hxK : x ∈ K.normalCore := fun g =>
    mem_centralizer_singleton_iff.mpr (commutatorElement_eq_one_iff_mul_comm.mp (h g))
  have hK : K.normalCore ≠ ⊥ := fun he => hx (mem_bot.mp (he ▸ hxK))
  apply hd
  exact mem_centralizer_iff.mpr fun y hy =>
    mem_centralizer_singleton_iff.mp (K.normalCore_le
      (monolith_le K.normalCore inferInstance hK hy))

private theorem commutator_chain (hs : GroupSI G) (n : ℕ) (d : ℕ → G)
    (hd : ∀ i < n, d i ∉ centralizer (↑(monolith G) : Set G)) :
    ∃ x g : ℕ → G, (∀ i, x i ≠ 1 ∧ x i ∈ monolith G) ∧
      ∀ i < n, x i = ⁅g i * x (i+1) * (g i)⁻¹, d i⁆ := by
  induction n generalizing d with
  | zero =>
    have hm := hs.monolith_ne_bot
    obtain ⟨a, ha, hmem⟩ := hs
    exact ⟨fun _ => a, fun _ => 1, fun _ => ⟨ha, hmem _ inferInstance hm⟩,
      fun i hi => (Nat.not_lt_zero i hi).elim⟩
  | succ n ih =>
    obtain ⟨x, g, hx, hrec⟩ := ih (fun i => d (i+1)) (fun i hi => hd _ (Nat.succ_lt_succ hi))
    obtain ⟨b, hb⟩ := some_conjugate (hd 0 (Nat.succ_pos n)) (hx 0).1
    let a := ⁅b * x 0 * b⁻¹, d 0⁆
    have ha : a ∈ monolith G :=
      commutator_le_left (monolith G) ⊤ (commutator_mem_commutator
        (monolith_normal.conj_mem _ (hx 0).2 b) (mem_top _))
    refine ⟨fun i => Nat.casesOn i a x, fun i => Nat.casesOn i b g, ?_, ?_⟩
    · rintro (_ | i)
      · exact ⟨hb, ha⟩
      · exact hx i
    · rintro (_ | i) hi
      · rfl
      · exact hrec i (Nat.lt_of_succ_lt_succ hi)

/-- Representatives separate the first n+1 cosets. When the two projections
of an enumerated pair agree we use the fixed pair (0,1) instead. -/
private theorem prefix_reps [Finite G] (C : Subgroup G) {n : ℕ} (hn : n < C.index) :
    ∃ a : ℕ → G, ∀ i j : ℕ, i ≤ n → j ≤ n → i ≠ j → (a i)⁻¹ * a j ∉ C := by
  classical
  let := Fintype.ofFinite (G ⧸ C)
  have hcard : Fintype.card (Fin (n + 1)) ≤ Fintype.card (G ⧸ C) := by
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, ← index_eq_card]
    exact hn
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hcard
  refine ⟨fun i => if hi : i ≤ n then (f ⟨i, Nat.lt_succ_of_le hi⟩).out else 1, ?_⟩
  intro i j hi hj hij he
  simp only [dite_eq_left hi, dite_eq_left hj] at he
  have heq := QuotientGroup.eq.mpr he
  rw [QuotientGroup.out_eq', QuotientGroup.out_eq'] at heq
  exact hij (congrArg Fin.val (f.injective heq))

private def leftIdx (k : ℕ) : ℕ :=
  if (Nat.unpair k).1 = (Nat.unpair k).2 then 0 else (Nat.unpair k).1

private def rightIdx (k : ℕ) : ℕ :=
  if (Nat.unpair k).1 = (Nat.unpair k).2 then 1 else (Nat.unpair k).2

private theorem finite_chain [Finite G] (hs : GroupSI G) {n : ℕ}
    (hn : n < (centralizer (↑(monolith G) : Set G)).index) :
    ∃ a x g : ℕ → G, x 0 ≠ 1 ∧ ∀ k < n,
      x k = ⁅g k * x (k+1) * (g k)⁻¹, (a (leftIdx k))⁻¹ * a (rightIdx k)⁆ := by
  obtain ⟨a, ha⟩ := prefix_reps _ hn
  let d (k : ℕ) := (a (leftIdx k))⁻¹ * a (rightIdx k)
  have hd (k : ℕ) (hk : k < n) : d k ∉ centralizer (↑(monolith G) : Set G) := by
    unfold d leftIdx rightIdx
    split
    · exact ha 0 1 (Nat.zero_le _) (Nat.succ_le_of_lt (Nat.zero_le k |>.trans_lt hk))
        Nat.zero_ne_one
    · exact ha _ _ ((Nat.unpair_left_le k).trans hk.le) ((Nat.unpair_right_le k).trans hk.le)
        (by assumption)
  obtain ⟨x, g, hx, hg⟩ := commutator_chain hs n d hd
  exact ⟨a, x, g, (hx 0).1, hg⟩

theorem allRF_index_bound {E : Set (GroupWord × GroupWord)} (h : AllRF.{u} E) :
    ∃ n : ℕ, ∀ (G : Type u) [Group G] [Finite G], GroupModels E G → GroupSI G →
      (centralizer (↑(monolith G) : Set G)).index ≤ n := by
  by_contra! hbad
  choose A inst fin hm hs hn using hbad
  choose a x g hx hrec using fun n => finite_chain (hs n) (hn n)
  let X (k : ℕ) (n : ℕ) := x n k
  let B (k : ℕ) (n : ℕ) := g n k
  let R (i : ℕ) (n : ℕ) := a n i
  obtain ⟨Q, _, _, f, hne, heq⟩ := exists_eventual_sep h hm (X 0) hx
  have step (k : ℕ) : f (X k) =
      ⁅f (B k) * f (X (k+1)) * (f (B k))⁻¹, (f (R (leftIdx k)))⁻¹ * f (R (rightIdx k))⁆ := by
    simp only [← map_inv, ← map_mul, ← map_commutatorElement]
    exact heq _ _ ((eventually_ge_atTop (k+1)).mono fun n hn' => hrec n k hn')
  have hall (k : ℕ) : f (X k) ≠ 1 := by
    induction k with
    | zero => exact hne
    | succ k ih =>
      intro he
      apply ih
      rw [step k, he]
      simp
  obtain ⟨i, j, hij, hcoll⟩ := Finite.exists_ne_map_eq_of_infinite (fun i => f (R i))
  apply hall (Nat.pair i j)
  rw [step]
  simp [leftIdx, rightIdx, Nat.unpair_pair, hij, hcoll]

end IU.Root.Ch17.JointGroups.Boundary
