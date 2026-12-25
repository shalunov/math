import PID.Types
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Pairing

/-! Binary programs and the countable-copy construction. Adapted from
JointGroupsSorted{CountableCopies,SeedProgram,SeedCapacity}Exact in
shalunov/math 6fcbf322f7427c66d562949b1380a8b2cf5c36c9, verified/.
The structures here use actual carriers in the ambient universe. -/

open scoped Cardinal Classical
universe u
namespace PIDVariant
noncomputable section

structure Binary (b : Cardinal.{u}) where
  X : Type u
  size : #X ≤ b
  inh : Nonempty X
  mul : X → X → X

def BinaryReceives {a b : Cardinal.{u}} (A : Binary a) (H : Binary b) : Prop :=
  ∃ e : A.X ↪ H.X, ∀ x y, H.mul (e x) (e y) = e (A.mul x y)

def BinaryCover (a b q : Cardinal.{u}) : Prop :=
  ∃ (I : Type u) (_ : #I ≤ q) (host : I → Binary b),
    ∀ A : Binary a, ∃ i, BinaryReceives A (host i)

def BinaryNumber (a b : Cardinal.{u}) : Cardinal.{u} :=
  sInf {q | BinaryCover a b q}

theorem binary_cover_nonempty {a b : Cardinal.{u}} (ha : ℵ₀ ≤ a) (hab : a ≤ b) :
    ∃ q, BinaryCover a b q := by
  have hb : Nonempty b.out := Cardinal.mk_ne_zero_iff.mp (by
    rw [Cardinal.mk_out]
    exact ne_of_gt (Cardinal.aleph0_pos.trans_le (ha.trans hab)))
  let I := b.out → b.out → b.out
  refine ⟨#I, I, le_rfl, fun m => ⟨b.out, (Cardinal.mk_out _).le, hb, m⟩, fun A => ?_⟩
  have := A.inh
  obtain ⟨e⟩ := (Cardinal.le_def _ b.out).mp ((A.size.trans hab).trans_eq (Cardinal.mk_out _).symm)
  refine ⟨(fun x y => e (A.mul (Function.invFun e x) (Function.invFun e y))), e, ?_⟩
  intro x y
  change e (A.mul (Function.invFun e (e x)) (Function.invFun e (e y))) = _
  rw [Function.leftInverse_invFun e.injective x, Function.leftInverse_invFun e.injective y]

theorem binary_pair_bound {X Y : Type u} {a : Cardinal.{u}} (ha : ℵ₀ ≤ a)
    (hx : #X ≤ a) (hy : #Y ≤ a) : #(X × Y) ≤ a := by
  rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id]
  exact (mul_le_mul' hx hy).trans_eq (Cardinal.mul_eq_self ha)

def countableSignatureCopies (S : Signature.{u}) : Signature.{u} :=
  ⟨S.sorts,S.Sym × ℕ,fun f => S.arity f.1,fun f => S.positive f.1,
    fun f i => S.input f.1 i,fun f => S.output f.1⟩

def distinguishedInput (S : Signature.{u}) (f : S.Sym) : Fin (S.arity f) :=
  ⟨0,S.positive f⟩

section DuplicateGuest
variable {S : Signature.{u}} {a : Cardinal.{u}} (A : Sets (countableSignatureCopies S) a)

theorem duplicateGuest_size (ha : ℵ₀ ≤ a) (s : S.sorts) : Cardinal.mk (A.X s × ℕ) ≤ a := by
  rw [Cardinal.mk_prod,Cardinal.mk_nat,Cardinal.lift_uzero,Cardinal.lift_aleph0]
  exact (mul_le_mul' (A.size s) ha)
    |>.trans_eq (Cardinal.mul_eq_self ha)

def duplicateGuestOp (f : S.Sym) (x : ∀ i, A.X (S.input f i) × ℕ) :
    A.X (S.output f) × ℕ :=
  let t := Nat.unpair (x (distinguishedInput S f)).2
  (A.op (f,t.1) (fun i => (x i).1),t.2)

def duplicateGuestTransport (ha : ℵ₀ ≤ a) : Sets S a :=
  ⟨fun s => A.X s × ℕ, duplicateGuest_size A ha,
    fun s => ⟨((A.inh s).some,0)⟩, duplicateGuestOp A⟩
end DuplicateGuest

section DuplicateHost
variable {S : Signature.{u}} {b : Cardinal.{u}} (H : Sets S b)

theorem duplicateHost_size (hpow : b ^ ℵ₀ = b) (s : S.sorts) :
    Cardinal.mk (ℕ → H.X s) ≤ b := by
  rw [Cardinal.mk_arrow,Cardinal.mk_nat,Cardinal.lift_uzero,Cardinal.lift_aleph0]
  exact (Cardinal.power_le_power_right (H.size s)).trans_eq hpow

def duplicateHostOp (f : (countableSignatureCopies S).Sym) (x : ∀ i, ℕ → H.X (S.input f.1 i)) :
    ℕ → H.X (S.output f.1) :=
  fun k => H.op f.1 (fun i => x i (if i = distinguishedInput S f.1 then Nat.pair f.2 k else 0))

def duplicateHostTransport (hpow : b ^ ℵ₀ = b) : Sets (countableSignatureCopies S) b :=
  ⟨fun s => ℕ → H.X s, duplicateHost_size H hpow, fun s => ⟨fun _ => (H.inh s).some⟩,
    duplicateHostOp H⟩
end DuplicateHost

theorem duplicate_transport_reads {S : Signature.{u}} {a b : Cardinal.{u}}
    (ha : ℵ₀ ≤ a) (hpow : b ^ ℵ₀ = b) (A : Sets (countableSignatureCopies S) a)
    (H : Sets S b) (h : SetReceives (duplicateGuestTransport A ha) H) :
    SetReceives A (duplicateHostTransport H hpow) := by
  obtain ⟨e,he⟩ := h
  let f (s : S.sorts) : A.X s ↪ (ℕ → H.X s) :=
    ⟨fun x k => e s (x,k),fun x y hxy => congrArg Prod.fst ((e s).injective (congrFun hxy 0))⟩
  refine ⟨f, ?_⟩
  intro g x
  funext k
  let y (i : Fin (S.arity g.1)) : A.X (S.input g.1 i) × ℕ :=
    (x i,if i = distinguishedInput S g.1 then Nat.pair g.2 k else 0)
  have hy : Nat.unpair (y (distinguishedInput S g.1)).2 = (g.2,k) := by
    unfold y
    rw [ite_eq_left rfl,Nat.unpair_pair]
  have h' := he g.1 y
  change H.op g.1 (fun i => e (S.input g.1 i) (y i)) =
    e (S.output g.1) (A.op g x,k)
  change H.op g.1 (fun i => e (S.input g.1 i) (y i)) =
    e (S.output g.1) (A.op (g.1,(Nat.unpair (y (distinguishedInput S g.1)).2).1)
      (fun i => (y i).1),(Nat.unpair (y (distinguishedInput S g.1)).2).2) at h'
  rw [hy] at h'
  exact h'

theorem sorted_countable_duplication {S : Signature.{u}} {a b : Cardinal.{u}}
    (ha : ℵ₀ ≤ a) (hpow : b ^ ℵ₀ = b) (q : Cardinal.{u}) :
    SetCover S a b q → SetCover (countableSignatureCopies S) a b q :=
  by
    rintro ⟨I,hI,H,hH⟩
    refine ⟨I,hI,fun i => duplicateHostTransport (H i) hpow, fun A => ?_⟩
    obtain ⟨i,hi⟩ := hH (duplicateGuestTransport A ha)
    exact ⟨i, duplicate_transport_reads ha hpow A _ hi⟩

abbrev SortedGuestName {S : Signature.{u}} {a : Cardinal.{u}} (A : Sets S a) :=
  Σ s : S.sorts, A.X s

inductive SeedInterpreterName {S : Signature.{u}} {a : Cardinal.{u}} (A : Sets S a)
  | tag (n : ℕ)
  | data (x : SortedGuestName A)
  | prefix (f : S.Sym) (w : List (SortedGuestName A))

section Compiler
variable {S : Signature.{u}} {a : Cardinal.{u}} (A : Sets S a)

def sourceArgumentWord (f : S.Sym) (x : ∀ i, A.X (S.input f i)) : List (SortedGuestName A) :=
  List.ofFn (fun i => ⟨S.input f i,x i⟩)

theorem sourceArgumentWord_injective (f : S.Sym) : Function.Injective (sourceArgumentWord A f) := by
  intro x y h
  have he := List.ofFn_injective h
  funext i
  exact eq_of_heq (Sigma.mk.inj_iff.mp (congrFun he i)).2

def seedRunStep (f : S.Sym) (w : List (SortedGuestName A)) : SeedInterpreterName A :=
  if h : ∃ x, sourceArgumentWord A f x = w then
    .data ⟨S.output f,A.op f h.choose⟩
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

theorem seedRunStep_complete (f : S.Sym) (x : ∀ i, A.X (S.input f i)) :
    seedRunStep A f (sourceArgumentWord A f x) =
      .data ⟨S.output f,A.op f x⟩ := by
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

theorem seedCompiler_fold_prefix (f : S.Sym) (x : ∀ i, A.X (S.input f i))
    (w l : List (SortedGuestName A)) (hh : w ++ l = sourceArgumentWord A f x) (hne : l ≠ []) :
    (l.map SeedInterpreterName.data).foldl (seedCompiledBinary A number mark) (.prefix f w) =
      .data ⟨S.output f,A.op f x⟩ := by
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

theorem seedCompiler_op_term (f : S.Sym) (x : ∀ i, A.X (S.input f i)) :
    seedOpTerm number (seedCompiledBinary A number mark) (.tag 0) f
      (fun i => .data ⟨S.input f i,x i⟩) = .data ⟨S.output f,A.op f x⟩ := by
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

def seedNameEquiv {S : Signature.{u}} {a : Cardinal.{u}} (A : Sets S a) :
    SeedInterpreterName A ≃ ULift.{u} ℕ ⊕ (SortedGuestName A ⊕ (S.Sym × List (SortedGuestName A))) where
  toFun
  | .tag n => .inl ⟨n⟩
  | .data x => .inr (.inl x)
  | .prefix f w => .inr (.inr (f,w))
  invFun
  | .inl n => .tag n.down
  | .inr (.inl x) => .data x
  | .inr (.inr p) => .prefix p.1 p.2
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with n|x|⟨f,w⟩ <;> rfl

theorem seedInterpreterName_card {S : Signature.{u}} [Countable S.sorts] [Countable S.Sym]
    {a : Cardinal.{u}} (A : Sets S a) (ha : ℵ₀ ≤ a) : Cardinal.mk (SeedInterpreterName A) ≤ a := by
  have hs : Cardinal.mk S.sorts ≤ a := Cardinal.mk_le_aleph0.trans ha
  have hraw : Cardinal.mk (SortedGuestName A) ≤ a := by
    rw [SortedGuestName, Cardinal.mk_sigma]
    apply (Cardinal.sum_le_sum _ (fun _ => a) A.size).trans
    rw [Cardinal.sum_const']
    exact (mul_le_mul' hs le_rfl).trans_eq (Cardinal.mul_eq_self ha)
  have hlist : Cardinal.mk (List (SortedGuestName A)) ≤ a :=
    (Cardinal.mk_list_le_max _).trans (max_le ha hraw)
  have hsym : Cardinal.mk S.Sym ≤ a := Cardinal.mk_le_aleph0.trans ha
  rw [Cardinal.mk_congr (seedNameEquiv A),Cardinal.mk_sum,Cardinal.lift_id,Cardinal.lift_id]
  have hn : Cardinal.mk (ULift.{u} ℕ) ≤ a := by simpa only [Cardinal.mk_uLift,Cardinal.mk_nat,Cardinal.lift_aleph0]
  have hrest : Cardinal.mk (SortedGuestName A ⊕ (S.Sym × List (SortedGuestName A))) ≤ a := by
    rw [Cardinal.mk_sum,Cardinal.lift_id,Cardinal.lift_id]
    exact (add_le_add hraw (binary_pair_bound ha hsym hlist)).trans_eq (Cardinal.add_eq_self ha)
  exact (add_le_add hn hrest).trans_eq (Cardinal.add_eq_self ha)

theorem seedTagTerm_map {X Y : Type u} (F : X → X → X) (G : Y → Y → Y) (e : X → Y)
    (h : ∀ x y, G (e x) (e y) = e (F x y)) (x : X) (n : ℕ) :
    seedTagTerm G (e x) n = e (seedTagTerm F x n) := by
  induction n with
  | zero => rfl
  | succ n ih => simpa only [seedTagTerm,ih] using h (seedTagTerm F x n) (seedTagTerm F x n)

theorem seedFold_map {X Y : Type u} (F : X → X → X) (G : Y → Y → Y) (e : X → Y)
    (h : ∀ x y, G (e x) (e y) = e (F x y)) (l : List X) (x : X) :
    (l.map e).foldl G (e x) = e (l.foldl F x) := by
  induction l generalizing x with
  | nil => rfl
  | cons y l ih => simp only [List.map_cons,List.foldl_cons,h,ih]

theorem seedOpTerm_map {S : Signature.{u}} (number : S.Sym ↪ ℕ) {X Y : Type u}
    (F : X → X → X) (G : Y → Y → Y) (e : X → Y)
    (h : ∀ x y, G (e x) (e y) = e (F x y)) (z : X)
    (f : S.Sym) (x : Fin (S.arity f) → X) :
    seedOpTerm number G (e z) f (fun i => e (x i)) = e (seedOpTerm number F z f x) := by
  unfold seedOpTerm
  rw [seedTagTerm_map F G e h,h]
  have ht := seedFold_map F G e h (List.ofFn x) (F (seedTagTerm F z (operationTag number f)) z)
  simpa only [List.map_ofFn,Function.comp_def] using ht

theorem seedConstantTerm_map {X Y : Type u} (F : X → X → X) (G : Y → Y → Y) (e : X → Y)
    (h : ∀ x y, G (e x) (e y) = e (F x y)) (z : X) (k : ℕ) :
    seedConstantTerm G (e z) k = e (seedConstantTerm F z k) := by
  unfold seedConstantTerm
  rw [seedTagTerm_map F G e h,h]

section ProgramBounds
variable {S : Signature.{u}} [Countable S.sorts] [Countable S.Sym]
variable {a b : Cardinal.{u}} (A : Sets S a) (ha : ℵ₀ ≤ a)
variable (number : S.Sym ↪ ℕ) (mark : ℕ → Option (SortedGuestName A))

def seedBinaryGuest : Binary a :=
  ⟨SeedInterpreterName A, seedInterpreterName_card A ha, ⟨.tag 0⟩, seedCompiledBinary A number mark⟩

theorem seedBinaryGuest_reads (H : Binary b) (h : BinaryReceives (seedBinaryGuest A ha number mark) H) :
    ∃ (o : H.X) (e : ∀ s, A.X s ↪ H.X),
      (∀ f x, seedOpTerm number H.mul o f (fun i => e (S.input f i) (x i)) =
         e (S.output f) (A.op f x)) ∧
      ∀ k z, mark k = some z → seedConstantTerm H.mul o k = e z.1 z.2 := by
  obtain ⟨d,hd⟩ := (show ∃ d : SeedInterpreterName A ↪ H.X, ∀ x y,
    H.mul (d x) (d y) = d (seedCompiledBinary A number mark x y) from h)
  let o := d (.tag 0)
  let e (s : S.sorts) : A.X s ↪ H.X :=
    ⟨fun y => d (.data ⟨s,y⟩),fun _ _ h => by
      have he := d.injective h
      injection he with hh
      exact eq_of_heq (Sigma.mk.inj_iff.mp hh).2⟩
  refine ⟨o,e,fun f x => ?_,fun k z hz => ?_⟩
  · change seedOpTerm number H.mul (d (.tag 0)) f (fun i => d (.data ⟨S.input f i,x i⟩)) = _
    rw [seedOpTerm_map _ _ _ _ hd,seedCompiler_op_term]
    rfl
  · change seedConstantTerm H.mul (d (.tag 0)) k = _
    rw [seedConstantTerm_map _ _ _ hd,seedCompiler_constant_term A number mark k z hz]
    rfl
end ProgramBounds

section SeedPool
variable {S : Signature.{u}} {b : Cardinal.{u}} (H : Binary b) (hb : ℵ₀ ≤ b)
variable (number : S.Sym ↪ ℕ)

def seedPoolOp (f : S.Sym) (x : Fin (S.arity f) → H.X × H.X) : H.X × H.X :=
  let o := (x (distinguishedInput S f)).1
  (o,seedOpTerm number H.mul o f (fun i => (x i).2))

def seedPoolSortedHost : Sets S b :=
  ⟨fun _ => H.X × H.X, fun _ => binary_pair_bound hb H.size H.size,
    fun _ => ⟨(H.inh.some,H.inh.some)⟩, seedPoolOp H number⟩

theorem seedPool_embed {a : Cardinal.{u}} (A : Sets S a) (o : H.X)
    (e : ∀ s, A.X s ↪ H.X)
    (h : ∀ f x, seedOpTerm number H.mul o f (fun i => e (S.input f i) (x i)) =
      e (S.output f) (A.op f x)) :
    SetReceives A (seedPoolSortedHost H hb number) := by
  refine ⟨fun s => ⟨fun x => (o,e s x),fun _ _ h' => (e s).injective (congrArg Prod.snd h')⟩, ?_⟩
  exact fun f x => Prod.ext rfl (h f x)
end SeedPool

theorem sorted_set_cover_of_binary {S : Signature.{u}} [Countable S.sorts] [Countable S.Sym]
    {a b : Cardinal.{u}} (ha : ℵ₀ ≤ a) (hab : a ≤ b) (q : Cardinal.{u}) :
    BinaryCover a b q → SetCover S a b q := by
  obtain ⟨n,hn⟩ := exists_injective_nat S.Sym
  let E : S.Sym ↪ ℕ := ⟨n,hn⟩
  rintro ⟨I,hI,H,hH⟩
  refine ⟨I,hI,fun i => seedPoolSortedHost (H i) (ha.trans hab) E, fun A => ?_⟩
  obtain ⟨i,hi⟩ := hH (seedBinaryGuest A ha E (fun _ => none))
  obtain ⟨o,e,he,_⟩ := seedBinaryGuest_reads A ha E (fun _ => none) (H i) hi
  exact ⟨i,seedPool_embed (H i) (ha.trans hab) E A o e he⟩

#print axioms binary_cover_nonempty
#print axioms sorted_countable_duplication
#print axioms seedBinaryGuest_reads
#print axioms sorted_set_cover_of_binary
end
end PIDVariant
