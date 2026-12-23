module
public import Mathlib.SetTheory.Cardinal.Regular
public import Mathlib.Data.Nat.Pairing
public import LevelDivisionBorelCodeExact

@[expose] public section
universe u
namespace InvariantsUniversality.KunenBorel
open scoped Classical Ordinal
open InvariantsUniversality.LevelDivision.Code
noncomputable section

abbrev Code := ℕ → ℕ
abbrev Rank := Set.Iio (Ordinal.omega 1)
abbrev Prior (a : Rank) := {b : Rank // b.val < a.val}

def pullTags (a : Rank) (b : Prior a) : ℕ :=
  let : Countable (Set.Iio a.val) := (Cardinal.countable_Iio_of_lt_omega_one a.property).to_subtype
  ((countable_iff_nonempty_embedding (α:=Set.Iio a.val)).mp inferInstance).some ⟨b.val.val,b.property⟩

theorem pullTags_injective (a : Rank) : Function.Injective (pullTags a) := by
  unfold pullTags
  intro x y e
  have e := (Function.Embedding.injective _ e)
  exact Subtype.ext (Subtype.ext (congrArg (fun (p : Set.Iio a.val) => p.val) e))

instance (a : Rank) : Countable (Prior a) := (pullTags_injective a).countable

def cons (n : ℕ) (c : Code) : Code
  | 0 => n
  | k+1 => c k

def tail (c : Code) : Code := fun k => c (k+1)

def rows (c : Code) (n : ℕ) : Code := fun k => c (Nat.pair n k)

def joinRows (c : ℕ → Code) : Code := fun k => c (Nat.unpair k).1 (Nat.unpair k).2

@[simp] theorem cons_head (n : ℕ) (c : Code) : cons n c 0 = n := rfl
@[simp] theorem tail_cons (n : ℕ) (c : Code) : tail (cons n c) = c := rfl
@[simp] theorem rows_joinRows (c : ℕ → Code) (n : ℕ) : rows (joinRows c) n = c n := by
  funext k
  simp [rows,joinRows,Nat.unpair_pair]

theorem tail_measurable : Measurable tail :=
  Measurable.of_eval (fun k => measurable_pi_apply (k+1))

theorem rows_measurable (n : ℕ) : Measurable (fun c => rows c n) :=
  Measurable.of_eval (fun k => measurable_pi_apply (Nat.pair n k))

variable {Z : Type u} (g : ℕ → Set Z)

def rankBody (a : Rank) (prev : Prior a → Code → Set Z) (c : Code) : Set Z :=
  if c 0 = 0 then g (c 1) else
  if c 0 = 1 then ⋃ b : Prior a, if pullTags a b = c 1 then (prev b (tail (tail c)))ᶜ else ∅ else
  if c 0 = 2 then ⋃ n : ℕ, ⋃ b : Prior a,
    if pullTags a b = rows (tail c) n 0 then prev b (tail (rows (tail c) n)) else ∅
  else ∅

def rankDecode (a : Rank) : Code → Set Z :=
  WellFounded.fix (InvImage.wf Subtype.val Ordinal.lt_wf)
    (fun a R => rankBody g a (fun b => R b.val b.property)) a

theorem rankDecode_eq (a : Rank) :
    rankDecode g a = rankBody g a (fun b => rankDecode g b.val) :=
  WellFounded.fix_eq _ _ a

def rankZero : Rank := ⟨0, Ordinal.omega_pos _⟩

theorem rankDecode_base (a : Rank) (n : ℕ) : rankDecode g a (cons 0 (cons n (fun _ => 0))) = g n := by
  rw [rankDecode_eq]
  simp [rankBody,cons]

theorem rankDecode_empty (a : Rank) : rankDecode g a (cons 3 (fun _ => 0)) = ∅ := by
  rw [rankDecode_eq]
  simp [rankBody,cons]

theorem rankDecode_compl (a : Rank) (b : Prior a) (c : Code) :
    rankDecode g a (cons 1 (cons (pullTags a b) c)) = (rankDecode g b.val c)ᶜ := by
  ext z
  rw [rankDecode_eq]
  have h0 : cons 1 (cons (pullTags a b) c) 0 ≠ 0 := Nat.one_ne_zero
  have h1 : cons 1 (cons (pullTags a b) c) 0 = 1 := rfl
  simp only [rankBody,ite_eq_right h0,ite_eq_left h1,tail_cons,Set.mem_iUnion]
  change (∃ d : Prior a, z ∈ (if pullTags a d = pullTags a b then _ else ∅)) ↔ _
  constructor
  · rintro ⟨d,hd⟩
    by_cases e : pullTags a d = pullTags a b
    · simpa only [ite_eq_left e,pullTags_injective a e,ite_true] using hd
    · simp [e] at hd
  · intro hz
    exact ⟨b, by simpa only [ite_eq_left rfl,ite_true] using hz⟩

theorem rankDecode_union (a : Rank) (b : ℕ → Prior a) (c : ℕ → Code) :
    rankDecode g a (cons 2 (joinRows (fun n => cons (pullTags a (b n)) (c n)))) =
      ⋃ n, rankDecode g (b n).val (c n) := by
  ext z
  rw [rankDecode_eq]
  let u := cons 2 (joinRows (fun n => cons (pullTags a (b n)) (c n)))
  have hz0 : u 0 ≠ 0 := by change (2:ℕ) ≠ _; omega
  have hz1 : u 0 ≠ 1 := by change (2:ℕ) ≠ _; omega
  have hz2 : u 0 = 2 := rfl
  change z ∈ rankBody g a (fun b => rankDecode g b.val) u ↔ _
  unfold rankBody
  rw [ite_eq_right hz0,ite_eq_right hz1,ite_eq_left hz2]
  simp only [u,tail_cons,rows_joinRows,cons_head,Set.mem_iUnion]
  constructor
  · rintro ⟨n,d,hd⟩
    by_cases e : pullTags a d = pullTags a (b n)
    · exact ⟨n, by simpa only [ite_eq_left e,pullTags_injective a e,ite_true] using hd⟩
    · simp [e] at hd
  · rintro ⟨n,hn⟩
    exact ⟨n,b n,by simpa only [ite_eq_left rfl,ite_true] using hn⟩

theorem rankDecode_covers (s : Set Z) (hs : @MeasurableSet Z (MeasurableSpace.generateFrom (Set.range g)) s) :
    ∃ (a : Rank) (c : Code), rankDecode g a c = s := by
  induction hs with
  | basic _ h =>
    obtain ⟨n,rfl⟩ := h
    exact ⟨rankZero,_,rankDecode_base g _ _⟩
  | empty => exact ⟨rankZero,_,rankDecode_empty g _⟩
  | compl s _ ih =>
    obtain ⟨a,c,ha⟩ := ih
    let b : Rank := ⟨Order.succ a.val, (Cardinal.isSuccLimit_omega 1).succ_lt a.property⟩
    exact ⟨b,_, (rankDecode_compl g b ⟨a,Order.lt_succ a.val⟩ c).trans (congrArg Set.compl ha)⟩
  | iUnion s _ ih =>
    choose a c h using ih
    let supA : Ordinal := ⨆ n, (a n).val
    have hs : supA < Ordinal.omega 1 := Ordinal.iSup_lt_omega_one (fun n => (a n).property)
    let A : Rank := ⟨Order.succ supA, (Cardinal.isSuccLimit_omega 1).succ_lt hs⟩
    let b (n : ℕ) : Prior A := ⟨a n,
      (Ordinal.le_iSup (fun k => (a k).val) n).trans_lt (Order.lt_succ supA)⟩
    exact ⟨A,_,(rankDecode_union g A b c).trans (congrArg (fun f : ℕ → Set Z => ⋃ n, f n) (funext h))⟩

end
end InvariantsUniversality.KunenBorel
#print axioms InvariantsUniversality.KunenBorel.rankDecode_covers
