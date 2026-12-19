module
public import Edges8
@[expose] public section
noncomputable section
open Set
namespace EAC.ResultI.Count.HP.Local

variable {n : ℕ} {P : Space n → ℝ → Prop}

structure Branch (n : ℕ) where
  S : Set (Space n)
  f : Space n → ℝ
  graph : Graph S f

def least (P : Space n → ℝ → Prop) (x : Space n) := sInf {t | P x t}
def domain (P : Space n → ℝ → Prop) := {x | ∃ t, P x t}

theorem least_in (hf : ∀ x, {t | P x t}.Finite) (x : Space n) (hx : x ∈ domain P) :
    IsLeast {t | P x t} (least P x) := by
  obtain ⟨a,ha⟩ := (hf x).isCompact.exists_isLeast hx
  rw [least,ha.csInf_eq]
  exact ha

theorem least_graph (hp : Binary P) (hf : ∀ x, {t | P x t}.Finite) :
    Graph (domain P) (least P) := by
  intro α U x t hx ht
  have hl : Pred U (fun a => ∀ b, P (x a) b → ¬ b < t a) := by
    apply allR (fun a b => P (x a) b → ¬ b < t a)
    have b := read_tuple U 1 0
    exact impl (hp (wv hx 1) b) (lt b (wc ht 1)).neg
  apply ((hp hx ht).conj hl).congr
  intro a
  change P (x a) (t a) ∧ _ ↔ x a ∈ domain P ∧ least P (x a) = t a
  constructor
  · rintro ⟨he,hl'⟩
    have h : x a ∈ domain P := ⟨_,he⟩
    have hm := least_in hf _ h
    exact ⟨h,le_antisymm (hm.2 he) (not_lt.mp (hl' _ hm.1))⟩
  rintro ⟨h,e⟩
  have hm := least_in hf _ h
  rw [e] at hm
  exact ⟨hm.1,fun b hb => (hm.2 hb).not_gt⟩

theorem enumerate {K : ℕ} (hp : Binary P) (hf : ∀ x, {t | P x t}.Finite)
    (hk : ∀ x, Size (P x) K) :
    ∃ A : Finset (Branch n), ∀ x t, P x t ↔ ∃ i ∈ A, x ∈ i.S ∧ i.f x = t := by
  classical
  induction K generalizing P with
  | zero =>
    refine ⟨∅,fun x t => ?_⟩
    simp
    intro h
    have hh := hk x {t} (by simpa using h)
    simp at hh
  | succ K ih =>
    let b : Branch n := ⟨_,_,least_graph hp hf⟩
    let Q := fun x t => P x t ∧ ¬(x ∈ b.S ∧ b.f x = t)
    have hq : Binary Q := fun hx ht => (hp hx ht).conj (b.graph hx ht).neg
    have hf' (x) : {t | Q x t}.Finite := (hf x).subset fun _ h => h.1
    have hk' (x) : Size (Q x) K := by
      intro s hs
      by_cases h : x ∈ b.S
      · have hb : P x (b.f x) := (least_in hf x h).1
        have ho : b.f x ∉ s := fun h' => (hs _ h').2 ⟨h,rfl⟩
        have he := hk x (insert (b.f x) s) fun t ht => by
          rcases Finset.mem_insert.mp ht with rfl|ht'
          · exact hb
          exact (hs _ ht').1
        rwa [Finset.card_insert_of_notMem ho,Nat.add_le_add_iff_right] at he
      have : s = ∅ := Finset.eq_empty_of_forall_notMem fun t ht => h ⟨t,(hs _ ht).1⟩
      simp [this]
    obtain ⟨A,hA⟩ := ih (P := Q) hq hf' hk'
    refine ⟨insert b A,fun x t => ?_⟩
    rw [Finset.exists_mem_insert,← hA]
    exact ⟨fun h => or_iff_not_imp_left.mpr fun hb => ⟨h,hb⟩,
      by rintro (⟨hx,rfl⟩|h); exact (least_in hf x hx).1; exact h.1⟩

def Allow (P : Space n → ℝ → Prop) (x : Space n) (a b : ℝ) :=
  (a = b ∧ P x a) ∨ (a < b ∧ ∀ t ∈ Ioo a b, P x t)

def accepted (P : Space n → ℝ → Prop) (g h : Branch n) :=
  {x | x ∈ g.S ∧ x ∈ h.S ∧ Allow P x (g.f x) (h.f x)}

theorem accepted_def (hp : Binary P) (g h : Branch n) : Def (accepted P g h) := by
  let Q := fun x a b => (x ∈ g.S ∧ g.f x = a) ∧ (x ∈ h.S ∧ h.f x = b) ∧ Allow P x a b
  have he : Pred (vars n) (fun x => ∃ a b, Q x a b) := by
    apply exR (fun x a => ∃ b, Q x a b)
    apply exR (fun (x : Space n × Point 1) b => Q x.1 (readV x.2 0) b)
    have x := wv (wv (identity n) 1) 1
    have a := wc (read_tuple (vars n) 1 0) 1
    have b := read_tuple (extra (vars n) 1) 1 0
    refine (g.graph x a).conj ((h.graph x b).conj (either ((eq a b).conj (hp x a))
      ((lt a b).conj ?_)))
    apply allR (fun (z : (Space n × Point 1) × Point 1) t =>
      t ∈ Ioo (readV z.1.2 0) (readV z.2 0) → P z.1.1 t)
    have t := read_tuple (extra (extra (vars n) 1) 1) 1 0
    exact impl ((lt (wc a 1) t).conj (lt t (wc b 1))) (hp (wv x 1) t)
  apply he.congr
  intro x
  constructor
  · rintro ⟨_,_,⟨ha,rfl⟩,⟨hb,rfl⟩,h'⟩
    exact ⟨ha,hb,h'⟩
  exact fun e => ⟨_,_,⟨e.1,rfl⟩,⟨e.2.1,rfl⟩,e.2.2⟩

end EAC.ResultI.Count.HP.Local
end
