module
public import JointGroupsSortedCountableCopiesExact
public import Mathlib.Data.List.OfFn

@[expose] public section
open scoped Cardinal Classical
universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

abbrev SortedGuestName {S : SortedOperationSignature.{u}} {a : Cardinal.{u}} (A : SortedSetCode S a) :=
  Σ s : S.sorts, A.carrier s

inductive SeedInterpreterName {S : SortedOperationSignature.{u}} {a : Cardinal.{u}} (A : SortedSetCode S a)
  | tag (n : ℕ)
  | data (x : SortedGuestName A)
  | prefix (f : S.Sym) (w : List (SortedGuestName A))

section Compiler
variable {S : SortedOperationSignature.{u}} {a : Cardinal.{u}} (A : SortedSetCode S a)

def sourceArgumentWord (f : S.Sym) (x : ∀ i, A.carrier (S.input f i)) : List (SortedGuestName A) :=
  List.ofFn (fun i => ⟨S.input f i,x i⟩)

theorem sourceArgumentWord_injective (f : S.Sym) : Function.Injective (sourceArgumentWord A f) := by
  intro x y h
  have he := List.ofFn_injective h
  funext i
  exact eq_of_heq (Sigma.mk.inj_iff.mp (congrFun he i)).2

def seedRunStep (f : S.Sym) (w : List (SortedGuestName A)) : SeedInterpreterName A :=
  if h : ∃ x, sourceArgumentWord A f x = w then
    .data ⟨S.output f,A.operate f h.choose⟩
  else .prefix f w

theorem seedRunStep_missing (f : S.Sym) (w : List (SortedGuestName A)) (h : w.length < S.arity f) :
    seedRunStep A f w = .prefix f w := by
  have hno : ¬ ∃ x, sourceArgumentWord A f x = w := by
    rintro ⟨x,hx⟩
    have hlen := congrArg List.length hx
    change (List.ofFn _).length = w.length at hlen
    rw [List.length_ofFn] at hlen
    exact Nat.ne_of_lt h hlen.symm
  rw [seedRunStep,dite_eq_right hno]

theorem seedRunStep_complete (f : S.Sym) (x : ∀ i, A.carrier (S.input f i)) :
    seedRunStep A f (sourceArgumentWord A f x) =
      .data ⟨S.output f,A.operate f x⟩ := by
  have h : ∃ y, sourceArgumentWord A f y = sourceArgumentWord A f x := ⟨x,rfl⟩
  rw [seedRunStep,dite_eq_left h,sourceArgumentWord_injective A f h.choose_spec]

variable (number : S.Sym ↪ ℕ) (mark : ℕ → Option (SortedGuestName A))

def operationTag (f : S.Sym) : ℕ := 4 * number f + 1
def permanentTag (k : ℕ) : ℕ := 4 * k + 2

theorem operationTag_injective : Function.Injective (operationTag number) := by
  intro f g h
  apply number.injective
  unfold operationTag at h
  omega

def seedCompiledBinary : SeedInterpreterName A → SeedInterpreterName A → SeedInterpreterName A
  | .tag n,.tag m =>
      if n = m then .tag (n+1)
      else if m = 0 then
        if hf : ∃ f, operationTag number f = n then .prefix hf.choose []
        else match mark (n / 4) with
          | some q => if n % 4 = 2 then .data q else .tag 0
          | none => .tag 0
      else .tag 0
  | .prefix f w,.data q => seedRunStep A f (w ++ [q])
  | _,_ => .tag 0

theorem seedCompiler_tags_self (n : ℕ) :
    seedCompiledBinary A number mark (.tag n) (.tag n) = .tag (n+1) := by
  simp [seedCompiledBinary]

theorem seedCompiler_starts (f : S.Sym) :
    seedCompiledBinary A number mark (.tag (operationTag number f)) (.tag 0) = .prefix f [] := by
  have h : ∃ g, operationTag number g = operationTag number f := ⟨f,rfl⟩
  have hn : operationTag number f ≠ 0 := by unfold operationTag; omega
  simp only [seedCompiledBinary,ite_eq_right hn,dite_eq_left h,ite_true]
  rw [operationTag_injective number h.choose_spec]

theorem seedCompiler_constant (k : ℕ) (q : SortedGuestName A) (hm : mark k = some q) :
    seedCompiledBinary A number mark (.tag (permanentTag k)) (.tag 0) = .data q := by
  have h : ¬ ∃ g, operationTag number g = permanentTag k := by
    rintro ⟨g,hg⟩
    unfold operationTag permanentTag at hg
    omega
  have hn : permanentTag k ≠ 0 := by unfold permanentTag; omega
  simp only [seedCompiledBinary,ite_eq_right hn,dite_eq_right h,ite_true]
  have hd : permanentTag k / 4 = k := by unfold permanentTag; omega
  have hm' : permanentTag k % 4 = 2 := by unfold permanentTag; omega
  rw [hd,hm]
  simp only [ite_eq_left hm']

theorem seedCompiler_fold_prefix (f : S.Sym) (x : ∀ i, A.carrier (S.input f i))
    (w l : List (SortedGuestName A)) (hh : w ++ l = sourceArgumentWord A f x) (hne : l ≠ []) :
    (l.map SeedInterpreterName.data).foldl (seedCompiledBinary A number mark) (.prefix f w) =
      .data ⟨S.output f,A.operate f x⟩ := by
  induction l generalizing w with
  | nil => exact False.elim (hne rfl)
  | cons y tail ih =>
      rw [List.map_cons,List.foldl_cons]
      change (tail.map SeedInterpreterName.data).foldl (seedCompiledBinary A number mark)
        (seedRunStep A f (w ++ [y])) = _
      have hfull : (w ++ [y]) ++ tail = sourceArgumentWord A f x := by
        simpa only [List.append_assoc,List.singleton_append] using hh
      by_cases ht : tail = []
      · subst tail
        rw [List.append_nil] at hfull
        simp only [List.map_nil,List.foldl_nil,hfull,seedRunStep_complete]
      · have hp : (w ++ [y]).length < S.arity f := by
          have hlen := congrArg List.length hfull
          change ((w ++ [y]) ++ tail).length = (List.ofFn _).length at hlen
          rw [List.length_append,List.length_ofFn] at hlen
          have htpos : 0 < tail.length := by
            cases tail with
            | nil => exact False.elim (ht rfl)
            | cons => simp
          omega
        rw [seedRunStep_missing A f _ hp]
        exact ih _ hfull ht

def seedTagTerm {X : Type u} (mul : X → X → X) (seed : X) : ℕ → X
  | 0 => seed
  | n+1 => let t := seedTagTerm mul seed n; mul t t

def seedOpTerm {X : Type u} (mul : X → X → X) (seed : X) (f : S.Sym)
    (argument : Fin (S.arity f) → X) : X :=
  (List.ofFn argument).foldl mul (mul (seedTagTerm mul seed (operationTag number f)) seed)

def seedConstantTerm {X : Type u} (mul : X → X → X) (seed : X) (k : ℕ) : X :=
  mul (seedTagTerm mul seed (permanentTag k)) seed

theorem seedCompiler_tag_term (n : ℕ) :
    seedTagTerm (seedCompiledBinary A number mark) (.tag 0) n = .tag n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [seedTagTerm,ih,seedCompiler_tags_self]

theorem seedCompiler_op_term (f : S.Sym) (x : ∀ i, A.carrier (S.input f i)) :
    seedOpTerm number (seedCompiledBinary A number mark) (.tag 0) f
      (fun i => .data ⟨S.input f i,x i⟩) = .data ⟨S.output f,A.operate f x⟩ := by
  unfold seedOpTerm
  rw [seedCompiler_tag_term,seedCompiler_starts]
  have hn : sourceArgumentWord A f x ≠ [] := by
    intro h
    have h' := congrArg List.length h
    change (List.ofFn _).length = [].length at h'
    rw [List.length_ofFn,List.length_nil] at h'
    exact Nat.ne_of_gt (S.positive f) h'
  have ht := seedCompiler_fold_prefix A number mark f x [] (sourceArgumentWord A f x) rfl hn
  simp only [sourceArgumentWord,List.map_ofFn] at ht
  exact ht

theorem seedCompiler_constant_term (k : ℕ) (q : SortedGuestName A) (hm : mark k = some q) :
    seedConstantTerm (seedCompiledBinary A number mark) (.tag 0) k = .data q := by
  rw [seedConstantTerm,seedCompiler_tag_term,seedCompiler_constant A number mark k q hm]
end Compiler

#print axioms seedCompiler_op_term
#print axioms seedCompiler_constant_term
end
end IU.Root.Ch17.JointGroups
