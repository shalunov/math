module
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Data.Nat.Find
public import Mathlib.Data.List.Basic

@[expose] public section
universe u v w
namespace IU.Root.Ch17.JointGroups
noncomputable section

def supportWord {I : Type u} {A : Type v} [AddCommMonoid A] (x : I →₀ A) : List (I × A) :=
  x.support.toList.map (fun i => (i,x i))

def wordSum {I : Type u} {A : Type v} [AddCommMonoid A] (w : List (I × A)) : I →₀ A :=
  (w.map (fun (i,a) => Finsupp.single i a)).sum

theorem wordSum_supportWord {I : Type u} {A : Type v} [AddCommMonoid A] (x : I →₀ A) :
    wordSum (supportWord x) = x := by
  unfold wordSum supportWord
  rw [List.map_map,Finset.sum_map_toList]
  exact Finsupp.sum_single x

def wordIndex {I : Type u} {A : Type v} (w : List (I × A)) (d : I) (k : ℕ) : I :=
  ((w[k]?).map Prod.fst).getD d

def wordGlyph {I : Type u} {A : Type v} (w : List (I × A)) (k : ℕ) : Option A :=
  (w[k]?).map Prod.snd

def readGlyph {A : Type v} {C : Type w} [Zero A] (tag : Option A → C) (c : C) : A := by
  classical
  exact if h : c ∈ Set.range (fun a => tag (some a)) then h.choose else 0

theorem readGlyph_hit {A : Type v} {C : Type w} [Zero A] (tag : Option A → C)
    (ht : Function.Injective tag) (a : A) : readGlyph tag (tag (some a)) = a := by
  have h : tag (some a) ∈ Set.range (fun a => tag (some a)) := ⟨a,rfl⟩
  unfold readGlyph
  rw [dite_eq_left h]
  exact Option.some.inj (ht h.choose_spec)

def readWord {J : Type u} {A : Type v} {C : Type w} [AddCommMonoid A]
    (tag : Option A → C) (idx : ℕ → J) (glyph : ℕ → C) : J →₀ A := by
  classical
  exact if h : ∃ n, glyph n = tag none then
    (List.ofFn (fun i : Fin (Nat.find h) => Finsupp.single (idx i.val) (readGlyph tag (glyph i.val)))).sum
  else 0

theorem readWord_recovers {I J : Type u} {A : Type v} {C : Type w} [AddCommMonoid A]
    (tag : Option A → C) (ht : Function.Injective tag) (f : I ↪ J) (d : I) (w : List (I × A)) :
    readWord tag (fun k => f (wordIndex w d k)) (fun k => tag (wordGlyph w k)) =
      wordSum (w.map (fun (i,a) => (f i,a))) := by
  classical
  have h : ∃ n, tag (wordGlyph w n) = tag none := ⟨w.length,by simp [wordGlyph]⟩
  have he : Nat.find h = w.length := by
    apply (Nat.find_eq_iff h).mpr
    refine ⟨by simp [wordGlyph],?_⟩
    intro k hk
    simp [wordGlyph,List.getElem?_eq_getElem hk,ht.eq_iff]
  unfold readWord
  rw [dite_eq_left h]
  rw [he]
  unfold wordSum
  rw [List.map_map]
  have hmap (g : I × A → J →₀ A) : w.map g = List.ofFn (fun i : Fin w.length => g (w.get i)) := by
    nth_rewrite 1 [← List.ofFn_get w]
    rw [List.map_ofFn]
    rfl
  rw [hmap]
  apply congrArg List.sum
  apply congrArg (@List.ofFn (J →₀ A) w.length)
  funext i
  simp only [wordIndex,wordGlyph,List.getElem?_eq_getElem i.isLt,Option.map_some,Option.getD_some,
    Function.comp_apply,readGlyph_hit tag ht]
  rfl

theorem wordSum_map_embDomain {I J : Type u} {A : Type v} [AddCommMonoid A]
    (e : I ↪ J) (w : List (I × A)) :
    wordSum (w.map (fun (i,a) => (e i,a))) = Finsupp.embDomain e (wordSum w) := by
  induction w with
  | nil => simp [wordSum]
  | cons x w ih =>
    obtain ⟨i,a⟩ := x
    simp only [wordSum,List.map_cons,List.sum_cons,Finsupp.embDomain_add,Finsupp.embDomain_single] at *
    rw [ih]

#print axioms readWord_recovers
end
end IU.Root.Ch17.JointGroups
