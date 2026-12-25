import GH.Base
import Mathlib.Data.Set.Card
import Mathlib.Data.Nat.Find

namespace GH
variable {X : Type*} {G : SimpleGraph X}

structure Exhaust (G : SimpleGraph X) where
  rel : ℕ → X → X → Prop
  eqv : ∀ i, Equivalence (rel i)
  inc : ∀ {i j}, i ≤ j → ∀ {v w}, rel i v w → rel j v w
  fin : ∀ i v, {w | rel i v w}.Finite
  reach : ∀ v w, G.Reachable v w ↔ ∃ i, rel i v w

variable (K : Exhaust G)

theorem nested {i j : ℕ} (h : i ≤ j) (v w : X) :
    Disjoint {z | K.rel i v z} {z | K.rel j w z} ∨
    {z | K.rel i v z} ⊆ {z | K.rel j w z} := by
  rw [Set.disjoint_left]
  by_cases e : K.rel j w v
  · exact .inr fun _ hz => (K.eqv j).trans e (K.inc h hz)
  · exact .inl fun _ hz hw => e ((K.eqv j).trans hw ((K.eqv j).symm (K.inc h hz)))

def E (m : ℕ) (v w : X) : Prop :=
  v = w ∨ ∃ i ≤ m, K.rel i v w ∧ {z | K.rel i v z}.ncard ≤ m + 1

theorem E_eqv (m : ℕ) : Equivalence (E K m) := by
  have shift {i : ℕ} {v w : X} (e : K.rel i v w) :
      {z | K.rel i v z} = {z | K.rel i w z} :=
    Set.ext fun _ => ⟨(K.eqv i).trans ((K.eqv i).symm e), (K.eqv i).trans e⟩
  refine ⟨fun _ => .inl rfl, ?_, ?_⟩
  · rintro v w (rfl | ⟨i,h,e,c⟩)
    · exact .inl rfl
    · exact .inr ⟨i,h,(K.eqv i).symm e, shift e ▸ c⟩
  · rintro v w z (rfl | ⟨i,h,e,c⟩) g
    · exact g
    rcases g with rfl | ⟨j,k,f,d⟩
    · exact .inr ⟨i,h,e,c⟩
    rcases le_total i j with l | l
    · exact .inr ⟨j,k,(K.eqv j).trans (K.inc l e) f, (shift (K.inc l e)).symm ▸ d⟩
    · exact .inr ⟨i,h,(K.eqv i).trans e (K.inc l f),c⟩

theorem E_inc {i j : ℕ} (h : i ≤ j) {v w : X} : E K i v w → E K j v w :=
  Or.imp_right fun ⟨k,l,e,c⟩ => ⟨k,l.trans h,e,c.trans (Nat.succ_le_succ h)⟩

theorem E_fin (m : ℕ) (v : X) : {w | E K m v w}.Finite := by
  apply (K.fin m v).subset
  rintro w (rfl | ⟨i,h,e,_⟩)
  · exact (K.eqv m).refl _
  · exact K.inc h e

theorem E_card (m : ℕ) (v : X) : {w | E K m v w}.ncard ≤ m + 1 := by
  classical
  let P := fun i => {z | K.rel i v z}.ncard ≤ m + 1
  by_cases h : ∃ i ≤ m, P i
  · obtain ⟨i,hi,p⟩ := h
    refine le_trans (Set.ncard_le_ncard ?_ (K.fin (Nat.findGreatest P m) v))
      (Nat.findGreatest_spec hi p)
    rintro w (rfl | ⟨j,hj,e,c⟩)
    · exact (K.eqv _).refl _
    · exact K.inc (Nat.le_findGreatest hj c) e
  · have s : {w | E K m v w} ⊆ {v} := by
      rintro w (rfl | ⟨i,hi,_,p⟩)
      · exact rfl
      · exact (h ⟨i,hi,p⟩).elim
    exact (Set.ncard_le_ncard s).trans (by simp)

theorem E_reach (v w : X) : G.Reachable v w ↔ ∃ m, E K m v w := by
  rw [K.reach]
  constructor
  · rintro ⟨i,e⟩
    exact ⟨max i {z | K.rel i v z}.ncard,.inr ⟨i,le_max_left ..,e,
      (le_max_right ..).trans (Nat.le_succ _)⟩⟩
  · rintro ⟨m,rfl | ⟨i,_,e,_⟩⟩
    · exact ⟨0,(K.eqv 0).refl _⟩
    · exact ⟨i,e⟩

variable (G) [G.LocallyFinite]

theorem covers (v : X) (n : ℕ) : ∃ m, ∀ w, Near G n v w → E K m v w := by
  refine Set.Finite.induction_on_subset (motive := fun s _ => ∃ m, ∀ w ∈ s, E K m v w)
    _ (ball_fin G n v) ⟨0, by simp⟩ ?_
  rintro w s hw _ _ ⟨j,f⟩
  obtain ⟨i,e⟩ := (E_reach K v w).mp (near_reach hw)
  refine ⟨max i j, ?_⟩
  rintro z (rfl | hz)
  · exact E_inc K (le_max_left ..) e
  · exact E_inc K (le_max_right ..) (f z hz)

open Classical in
noncomputable def a (v : X) (n : ℕ) : ℕ := Nat.find (covers G K v n)

theorem a_le (v : X) (n m : ℕ) : a G K v n ≤ m ↔ ∀ w, Near G n v w → E K m v w := by
  classical
  exact ⟨fun h w e => E_inc K h (Nat.find_spec (covers G K v n) w e),
    Nat.find_min' (covers G K v n)⟩
end GH
