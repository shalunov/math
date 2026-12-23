module
public import JointGroupsSortedSeedProgramExact
public import UniformArrayCoreExact

@[expose] public section
open scoped Cardinal Classical
universe u
namespace IU.Root.Ch17.JointGroups
open IU.Root.Packing
noncomputable section

structure BinarySetCode (b : Cardinal.{u}) where
  carrier : Set (Slot b)
  nonempty : carrier.Nonempty
  mul : carrier → carrier → carrier

def BinarySetReceives {a b : Cardinal.{u}} (A : BinarySetCode a) (H : BinarySetCode b) : Prop :=
  ∃ e : A.carrier ↪ H.carrier, ∀ x y, H.mul (e x) (e y) = e (A.mul x y)

def BinarySetCover (a b q : Cardinal.{u}) := CofinalAt (BinarySetReceives (a:=a) (b:=b)) q

def seedNameEquiv {S : SortedOperationSignature.{u}} {a : Cardinal.{u}} (A : SortedSetCode S a) :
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

theorem seedInterpreterName_card {S : SortedOperationSignature.{u}} [Countable S.sorts] [Countable S.Sym]
    {a : Cardinal.{u}} (A : SortedSetCode S a) (ha : ℵ₀ ≤ a) : Cardinal.mk (SeedInterpreterName A) ≤ a := by
  have hs : Cardinal.mk S.sorts ≤ a := Cardinal.mk_le_aleph0.trans ha
  let f (x : SortedGuestName A) := (toOrdinalSlots hs x.1,x.2.val)
  have hf : Function.Injective f := by
    intro x y h
    obtain ⟨s,x⟩ := x
    obtain ⟨t,y⟩ := y
    have he : s = t := (toOrdinalSlots hs).injective (congrArg Prod.fst h)
    subst t
    exact congrArg (Sigma.mk s) (Subtype.ext (congrArg Prod.snd h))
  have hraw : Cardinal.mk (SortedGuestName A) ≤ a :=
    (Cardinal.mk_le_of_injective hf).trans
      (slot_card_pair ha (Cardinal.mk_ord_toType a).le (Cardinal.mk_ord_toType a).le)
  have hlist : Cardinal.mk (List (SortedGuestName A)) ≤ a :=
    (Cardinal.mk_list_le_max _).trans (max_le ha hraw)
  have hsym : Cardinal.mk S.Sym ≤ a := Cardinal.mk_le_aleph0.trans ha
  rw [Cardinal.mk_congr (seedNameEquiv A),Cardinal.mk_sum,Cardinal.lift_id,Cardinal.lift_id]
  have hn : Cardinal.mk (ULift.{u} ℕ) ≤ a := by simpa only [Cardinal.mk_uLift,Cardinal.mk_nat,Cardinal.lift_aleph0]
  have hrest : Cardinal.mk (SortedGuestName A ⊕ (S.Sym × List (SortedGuestName A))) ≤ a := by
    rw [Cardinal.mk_sum,Cardinal.lift_id,Cardinal.lift_id]
    exact (add_le_add hraw (slot_card_pair ha hsym hlist)).trans_eq (Cardinal.add_eq_self ha)
  exact (add_le_add hn hrest).trans_eq (Cardinal.add_eq_self ha)

def normalizedBinarySet {X : Type u} {a : Cardinal.{u}} (h : Cardinal.mk X ≤ a) (x : X)
    (mul : X → X → X) : BinarySetCode a :=
  ⟨normalizedSetSort h,⟨toOrdinalSlots h x,⟨x,rfl⟩⟩,
    fun a b => normalizedSortIso h (mul ((normalizedSortIso h).symm a) ((normalizedSortIso h).symm b))⟩

theorem normalizedBinarySet_reads {X : Type u} {a b : Cardinal.{u}} (h : Cardinal.mk X ≤ a) (x : X)
    (mul : X → X → X) (H : BinarySetCode b)
    (hr : BinarySetReceives (normalizedBinarySet h x mul) H) :
    ∃ e : X ↪ H.carrier, ∀ x y, H.mul (e x) (e y) = e (mul x y) := by
  obtain ⟨e,he⟩ := hr
  let e' := (normalizedSortIso h).toEmbedding.trans e
  refine ⟨e',fun a b => ?_⟩
  have h₁ := he (normalizedSortIso h a) (normalizedSortIso h b)
  change H.mul (e' a) (e' b) =
    e' (mul ((normalizedSortIso h).symm (normalizedSortIso h a))
      ((normalizedSortIso h).symm (normalizedSortIso h b))) at h₁
  simpa only [Equiv.symm_apply_apply] using h₁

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

theorem seedOpTerm_map {S : SortedOperationSignature.{u}} (number : S.Sym ↪ ℕ) {X Y : Type u}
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
variable {S : SortedOperationSignature.{u}} [Countable S.sorts] [Countable S.Sym]
variable {a b : Cardinal.{u}} (A : SortedSetCode S a) (ha : ℵ₀ ≤ a)
variable (number : S.Sym ↪ ℕ) (mark : ℕ → Option (SortedGuestName A))

def seedBinaryGuest : BinarySetCode a :=
  normalizedBinarySet (seedInterpreterName_card A ha) (.tag 0) (seedCompiledBinary A number mark)

theorem seedBinaryGuest_reads (H : BinarySetCode b) (h : BinarySetReceives (seedBinaryGuest A ha number mark) H) :
    ∃ (o : H.carrier) (e : ∀ s, A.carrier s ↪ H.carrier),
      (∀ f x, seedOpTerm number H.mul o f (fun i => e (S.input f i) (x i)) =
         e (S.output f) (A.operate f x)) ∧
      ∀ k z, mark k = some z → seedConstantTerm H.mul o k = e z.1 z.2 := by
  obtain ⟨d,hd⟩ := normalizedBinarySet_reads (seedInterpreterName_card A ha) (.tag 0)
    (seedCompiledBinary A number mark) H h
  let o := d (.tag 0)
  let e (s : S.sorts) : A.carrier s ↪ H.carrier :=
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
variable {S : SortedOperationSignature.{u}} {b : Cardinal.{u}} (H : BinarySetCode b) (hb : ℵ₀ ≤ b)
variable (number : S.Sym ↪ ℕ)

def seedPoolOp (f : S.Sym) (x : Fin (S.arity f) → H.carrier × H.carrier) : H.carrier × H.carrier :=
  let o := (x (distinguishedInput S f)).1
  (o,seedOpTerm number H.mul o f (fun i => (x i).2))

def seedPoolSortedHost : SortedSetCode S b :=
  normalizedSortedSet (fun _ => H.carrier × H.carrier)
    (fun _ => ⟨(⟨H.nonempty.choose,H.nonempty.choose_spec⟩,⟨H.nonempty.choose,H.nonempty.choose_spec⟩)⟩)
    (fun _ => slot_card_pair hb ((Cardinal.mk_subtype_le _).trans_eq (Cardinal.mk_ord_toType _))
      ((Cardinal.mk_subtype_le _).trans_eq (Cardinal.mk_ord_toType _)))
    (seedPoolOp H number)

theorem seedPool_embed {a : Cardinal.{u}} (A : SortedSetCode S a) (o : H.carrier)
    (e : ∀ s, A.carrier s ↪ H.carrier)
    (h : ∀ f x, seedOpTerm number H.mul o f (fun i => e (S.input f i) (x i)) =
      e (S.output f) (A.operate f x)) :
    SortedSetReceives A (seedPoolSortedHost H hb number) := by
  apply into_normalizedSortedSet A _ _ _ (seedPoolOp H number)
    (fun s => ⟨fun x => (o,e s x),fun _ _ h => (e s).injective (congrArg Prod.snd h)⟩)
  exact fun f x => Prod.ext rfl (h f x)
end SeedPool

theorem sorted_set_cover_of_binary {S : SortedOperationSignature.{u}} [Countable S.sorts] [Countable S.Sym]
    {a b : Cardinal.{u}} (ha : ℵ₀ ≤ a) (hab : a ≤ b) (q : Cardinal.{u}) :
    BinarySetCover a b q → SortedSetCover S a b q := by
  obtain ⟨n,hn⟩ := exists_injective_nat S.Sym
  let E : S.Sym ↪ ℕ := ⟨n,hn⟩
  refine cofinalAt_of_coding (fun A => seedBinaryGuest A ha E (fun _ => none))
    (fun H => seedPoolSortedHost H (ha.trans hab) E) (fun A H h => ?_) q
  obtain ⟨o,e,he,_⟩ := seedBinaryGuest_reads A ha E (fun _ => none) H h
  exact seedPool_embed H (ha.trans hab) E A o e he

#print axioms seedBinaryGuest_reads
#print axioms sorted_set_cover_of_binary
end
end IU.Root.Ch17.JointGroups
