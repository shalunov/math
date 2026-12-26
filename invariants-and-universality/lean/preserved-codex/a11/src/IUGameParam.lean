import IUGameDet

/-! A direct category argument for games with Borel parameterized payoff.
Each move in the auxiliary game supplies a finite binary prescription along
with the original move. Earlier prescriptions have priority. A strategy can
be specialized on a comeager set by letting the opponent fill every gap
before the next prescription of the strategy. -/
namespace IUA11.Game
open Set Filter
open scoped Classical
noncomputable section

def GenericWinner (W : Set (X × Play)) :=
  ∀ y : X, ∀ n, ∃ x : X, ∃ m p : ℕ, PiNat.cylinder x m ⊆ PiNat.cylinder y n ∧
    (p = 0 ∨ p = 1) ∧ ∀ᶠ z in residual X, z ∈ PiNat.cylinder x m →
      wins p {q | (z,q) ∈ W}

namespace Param
private def split := (exists_surjective_nat (ℕ × List Bool)).choose
private def join := Function.surjInv (show Function.Surjective split from
  (exists_surjective_nat (ℕ × List Bool)).choose_spec)
private theorem split_join (a : ℕ × List Bool) : split (join a) = a :=
  Function.surjInv_eq _ _

def cut (n b : ℕ) := max (n+1) (split b).2.length
def bit (b j : ℕ) : Bool := ((split b).2[j]?).getD false

private theorem bound (z : Play) (j : ℕ) : ∃ n, j < cut n (z n) :=
  ⟨j,lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)⟩

def param (y : X) (k : ℕ) (z : Play) : X := fun j =>
  if j < k then y j else bit (z (Nat.find (bound z j))) j

def proj (z : Play) : Play := fun n => (split (z n)).1

theorem aux_meas (W : Set (X × Play)) (h : MeasurableSet W) (y : X) (k : ℕ) :
    MeasurableSet {z : Play | (param y k z, proj z) ∈ W} := by
  have hq : Measurable proj :=
    Measurable.of_eval fun n => (measurable_of_countable
      (fun i => (split i).1)).comp (measurable_pi_apply n)
  have hx : Measurable (param y k) := by
    apply Measurable.of_eval
    intro j
    unfold param
    by_cases e : j < k
    · simp only [ite_eq_left e]; exact measurable_const
    simp only [ite_eq_right e]
    have hm : Measurable (fun z => Nat.find (bound z j)) :=
      measurable_find (fun z => bound z j) (fun n => ((Set.to_countable
        {b | j < cut n b}).measurableSet).preimage (measurable_pi_apply n))
    exact (measurable_from_prod_countable_left (f := fun q : Play × ℕ => bit (q.1 q.2) j)
      (fun n => (measurable_of_countable (fun b => bit b j)).comp (measurable_pi_apply n))).comp
      (measurable_id.prodMk hm)
  exact h.preimage (hx.prodMk hq)

/-- An opponent move can fill through the current round, with agreement
on any new coordinates covered by the response as well. -/
def fits (s : Strategy) (x : X) (l : List ℕ) (a b : ℕ) :=
  (split b).1 = a ∧ (∀ j < cut l.length b, bit b j = x j) ∧
  ∀ j, cut l.length b ≤ j → j < cut (l.length + 1) (s (l ++ [b])) →
    bit (s (l ++ [b])) j = x j

theorem generic (s : Strategy) :
    ∀ᶠ x in residual X, ∀ l a, ∃ b, fits s x l a b := by
  refine eventually_countable_forall.mpr fun l => eventually_countable_forall.mpr fun a => ?_
  apply residual_of_prefix
  intro x n
  let L := max n (l.length + 1)
  let b := join (a,past x L)
  let v := s (l ++ [b])
  let y (j : ℕ) := if j < L then x j else bit v j
  have bl : cut l.length b = L := by
    simp only [cut,b,split_join,past_length]
    exact max_eq_right (le_max_right _ _)
  refine ⟨y,PiNat.mem_cylinder_iff.mpr (fun j hj => ite_eq_left (hj.trans_le (le_max_left _ _))),
    max L (cut (l.length+1) v),?_⟩
  intro z hz
  have eq := PiNat.mem_cylinder_iff.mp hz
  refine ⟨b,by simp [b,split_join],?_,?_⟩
  · rw [bl]
    intro j hj
    rw [eq j (hj.trans_le (le_max_left _ _)),show y j = x j from ite_eq_left hj]
    simp only [bit,b,split_join,past,List.getElem?_eq_getElem
      (show j < (List.ofFn fun i : Fin L => x i.val).length by simpa),List.getElem_ofFn]
    rfl
  · intro j hj hk
    rw [bl] at hj
    rw [eq j (hk.trans_le (le_max_right _ _))]
    exact (ite_eq_right hj.not_gt).symm

def response (s : Strategy) (x : X) (p : ℕ)
    (hx : ∀ l a, ∃ b, fits s x l a b) (l : List ℕ) (a : ℕ) :=
  if l.length % 2 = p then s l else (hx l a).choose

def liftHistory (s : Strategy) (x : X) (p : ℕ)
    (hx : ∀ l a, ∃ b, fits s x l a b) (h : List ℕ) : List ℕ :=
  h.foldl (fun l a => l ++ [response s x p hx l a]) []

theorem specialized (W : Set (X × Play)) (y : X) (k p : ℕ)
    (s : Strategy)
    (hs : ∀ z, follows p s z → ((param y k z, proj z) ∈ W ↔ p = 0)) (x : X)
    (hi : ∀ j < k, x j = y j)
    (hr : ∀ j, k ≤ j → j < cut 0 (s []) → bit (s []) j = x j)
    (hx : ∀ l a, ∃ b, fits s x l a b) :
    wins p {q | (x,q) ∈ W} := by
  let L := liftHistory s x p hx
  refine ⟨fun l => (split (s (L l))).1,?_⟩
  intro z hz
  let q n := response s x p hx (L (past z n)) (z n)
  have hl (n : ℕ) : past q n = L (past z n) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [past_succ,past_succ,ih]
      simp only [L,liftHistory,List.foldl_append,List.foldl_cons,List.foldl_nil]
      rfl
  have own (n : ℕ) (h : n%2 = p) : q n = s (past q n) := by
    have e : (L (past z n)).length % 2 = p := by rw [← hl,past_length,h]
    rw [hl]
    exact ite_eq_left e
  have other (n : ℕ) (h : n%2 ≠ p) : fits s x (past q n) (z n) (q n) := by
    have e : (L (past z n)).length % 2 ≠ p := by rwa [← hl,past_length]
    rw [hl]
    unfold q response
    rw [ite_eq_right e]
    exact (hx _ _).choose_spec
  have hp : proj q = z := by
    funext n
    by_cases h : n%2 = p
    · exact (congrArg (fun b => (split b).1) ((own n h).trans
        (congrArg s (hl n)))).trans (hz n h).symm
    exact (other n h).1
  have hg : param y k q = x := by
    funext j
    unfold param
    split
    next h => exact (hi j h).symm
    next h =>
      let n := Nat.find (bound q j)
      have hn : j < cut n (q n) := Nat.find_spec (bound q j)
      change bit (q n) j = x j
      by_cases hw : n%2 = p
      · rw [own n hw] at hn ⊢
        cases hh : n with
        | zero => rw [hh] at hn; exact hr j (not_lt.mp h) hn
        | succ n =>
          rw [hh] at hn hw
          have hne : n%2 ≠ p := by omega
          have ho := (other n hne).2.2 j
          rw [past_length] at ho
          rw [past_succ] at hn ⊢
          exact ho (not_lt.mp (Nat.find_min (bound q j) (by rw [show Nat.find (bound q j) = n+1 from hh]; omega))) hn
      · have ho := (other n hw).2.1 j
        rw [past_length] at ho
        exact ho hn
  have hw := hs q own
  rw [hg,hp] at hw
  exact hw

end Param
open Param

theorem bob_baire {W : Set (X × Play)} (h : MeasurableSet W) : GenericWinner W := by
  intro y k
  obtain ⟨p,hp,s,hs⟩ : ∃ p : ℕ, (p = 0 ∨ p = 1) ∧
      wins p {z : Play | (param y k z, proj z) ∈ W} := by
    rcases determined _ (aux_meas W h y k) with ha | hb
    · exact ⟨0,.inl rfl,ha⟩
    · exact ⟨1,.inr rfl,hb⟩
  let x : X := fun j => if j < k then y j else bit (s []) j
  let m := max k (cut 0 (s []))
  have sub : PiNat.cylinder x m ⊆ PiNat.cylinder y k := by
    intro z hz
    exact PiNat.mem_cylinder_iff.mpr fun j hj =>
      (PiNat.mem_cylinder_iff.mp hz _ (hj.trans_le (le_max_left _ _))).trans (ite_eq_left hj)
  refine ⟨x,m,p,sub,hp,?_⟩
  filter_upwards [generic s] with z hz
  intro he
  apply specialized W y k p s hs z (PiNat.mem_cylinder_iff.mp (sub he)) _ hz
  intro j hj hk
  rw [PiNat.mem_cylinder_iff.mp he j (hk.trans_le (le_max_right _ _))]
  exact (ite_eq_right hj.not_gt).symm

end
end IUA11.Game
