import FiniteChains
/-!
Finite poset version of the corner argument in Wright, §2.
Only principal ideals need to have bounded width.
-/
noncomputable section
open scoped Classical
open Finset MedianCore.Chains
namespace IUMedian.Thin
variable {I : Type*} [PartialOrder I] {P A : Finset I} {d n : ℕ} {h k : I}

def Narrow (P : Finset I) (d : ℕ) : Prop :=
  ∀ h ∈ P, Width (P.filter (· < h)) d

theorem Narrow.mono (hs : Narrow P d) (hA : A ⊆ P) : Narrow A d := by
  intro a ha
  exact (hs a (hA ha)).mono (filter_subset_filter _ hA)

def Parent (P : Finset I) (k h : I) :=
  k ∈ P ∧ k < h ∧ ∀ j ∈ P, k < j → j < h → False

def Active (P : Finset I) (d : ℕ) : ℕ → I → Prop :=
  Nat.rec (motive:=fun _ => I → Prop) (fun _ => True)
    (fun _ prev h => ∃ A ⊆ P, Anti A ∧ A.card = d ∧ ∀ k ∈ A, k < h ∧ prev k)

theorem degree_inc (ha : h ∈ P) (hlt : h < k) :
    (P.filter (· < h)).card < (P.filter (· < k)).card := by
  apply card_lt_card
  exact ⟨fun _ hu => mem_filter.mpr ⟨(mem_filter.mp hu).1,
    (mem_filter.mp hu).2.trans hlt⟩, fun s =>
    lt_irrefl h (mem_filter.mp (s (mem_filter.mpr ⟨ha,hlt⟩))).2⟩

theorem active_bdd (hd : 0 < d) (a : Active P d n h) :
    n ≤ (P.filter (· < h)).card := by
  induction n generalizing h with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    obtain ⟨A,hA,_,c,t⟩ := a
    obtain ⟨k,hk⟩ := card_pos.mp (hd.trans_eq c.symm)
    exact (ih (t k hk).2).trans_lt (degree_inc (hA hk) (t k hk).1)

theorem active_mono (hl : h ≤ k) (a : Active P d n h) : Active P d n k := by
  cases n with
  | zero => exact True.intro
  | succ n =>
    obtain ⟨A,hA,ant,c,t⟩ := a
    exact ⟨A,hA,ant,c,fun j hj => ⟨lt_of_lt_of_le (t j hj).1 hl,(t j hj).2⟩⟩

theorem inactive (P : Finset I) (hd : 0 < d) (h : I) :
    ∃ n : ℕ, ¬ Active P d (n+1) h :=
  ⟨(P.filter (· < h)).card, fun a => (Nat.not_succ_le_self _) (active_bdd hd a)⟩

def lev (P : Finset I) (hd : 0 < d) (h : I) := Nat.find (inactive P hd h)

variable {hd : 0 < d}

theorem level_iff : Active P d n h ↔ n ≤ lev P hd h := by
  induction n generalizing h with
  | zero => exact iff_of_true True.intro (Nat.zero_le _)
  | succ n ih =>
    constructor
    · intro a
      have nm : n ≤ lev P hd h := by
        obtain ⟨A,hA,_,c,t⟩ := a
        obtain ⟨k,hk⟩ := card_pos.mp (hd.trans_eq c.symm)
        exact ih.mp (active_mono (t k hk).1.le (t k hk).2)
      by_contra! l
      have e : lev P hd h = n := by omega
      have hn : ¬ Active P d (lev P hd h + 1) h := Nat.find_spec (inactive P hd h)
      rw [e] at hn
      exact hn a
    · intro he
      exact by_contradiction (Nat.find_min (inactive P hd h) (Nat.lt_of_succ_le he))

theorem lev_mono (P : Finset I) (hd : 0 < d) : Monotone (lev P hd) :=
  fun _ _ l => level_iff.mp (active_mono l (level_iff.mpr le_rfl))

theorem lev_drop (hs : Narrow P (d+1)) (n : ℕ) :
    Narrow (P.filter (fun h => lev P (Nat.succ_pos d) h = n)) d := by
  let e := Nat.succ_pos d
  intro h hh A ha anti
  obtain ⟨hP,hn⟩ := mem_filter.mp hh
  have sub : A ⊆ P.filter (· < h) := fun _ hj => mem_filter.mpr
    ⟨(mem_filter.mp (mem_filter.mp (ha hj)).1).1,(mem_filter.mp (ha hj)).2⟩
  have hb := hs h hP A sub anti
  by_contra! b
  have hh' : Active P (d+1) (n+1) h := by
    refine ⟨A,fun _ hj => (mem_filter.mp (sub hj)).1,anti,by omega,?_⟩
    intro k hk
    exact ⟨(mem_filter.mp (sub hk)).2,
      (level_iff (hd:=e)).mpr (mem_filter.mp (mem_filter.mp (ha hk)).1).2.ge⟩
  exact (Nat.not_succ_le_self n) ((level_iff (hd:=e)).mp hh' |>.trans hn.le)


theorem hit (hs : Narrow P d) (ht : h ∈ P) (ha : Active P d (n+1) k)
    (hk : k ≤ h) {j : I} (hj : j ∈ P) (jl : j < h)
    (av : ∀ z ∈ P, z < k → ¬ j < z) :
    Active P d n j := by
  obtain ⟨A,hA,aa,ac,f⟩ := ha
  by_contra hn
  have ne (z : I) (hz : z ∈ A) : ¬ z ≤ j :=
    fun e => hn (active_mono e (f z hz).2)
  have nj : j ∉ A := fun e => ne j e le_rfl
  have sub : insert j A ⊆ P.filter (· < h) := by
    intro i hi
    rcases mem_insert.mp hi with rfl|hi
    · exact mem_filter.mpr ⟨hj,jl⟩
    · exact mem_filter.mpr ⟨hA hi,lt_of_lt_of_le (f i hi).1 hk⟩
  have ai : Anti (insert j A) := by
    intro u hu v hv lt
    rcases mem_insert.mp hu with rfl|hu₁ <;> rcases mem_insert.mp hv with rfl|hv₁
    · exact lt_irrefl _ lt
    · exact av _ (hA hv₁) (f _ hv₁).1 lt
    · exact ne _ hu₁ lt.le
    · exact aa _ hu₁ _ hv₁ lt
  have hh := hs _ ht _ sub ai
  rw [card_insert_of_notMem nj, ac] at hh
  omega

def Within (P A : Finset I) :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ j ∈ P, a ≤ j → j ≤ b → j ∈ A

theorem oscillation (hs : Narrow P d) (hd : 0 < d) (sub : A ⊆ P)
    (cv : Within P A) (ha : h ∈ A) (hk : k ∈ A) (l : k < h)
    {j : I} (par : Parent P j h) (out : j ∉ A) :
    lev P hd h ≤ lev P hd k + 2 := by
  by_contra! gt
  have a : Active P d (lev P hd k + 2 + 1) h := (level_iff (hd:=hd)).mpr gt
  have b := hit hs (sub ha) a le_rfl par.1 par.2.1 (fun z hz a b => par.2.2 z hz b a)
  have c : Active P d (lev P hd k + 1) k := hit hs (sub ha) b par.2.1.le (sub hk) l
    (fun _ _ hj hl => out (cv _ hk _ ha _ par.1 (hl.trans hj).le par.2.1.le))
  exact (Nat.not_succ_le_self _) ((level_iff (hd:=hd)).mp c)

end IUMedian.Thin
