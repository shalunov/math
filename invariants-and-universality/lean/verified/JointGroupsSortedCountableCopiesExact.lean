module
public import JointGroupsSortedSetNormalizeExact
public import Mathlib.Data.Nat.Pairing

@[expose] public section
open scoped Cardinal
universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

def countableSignatureCopies (S : SortedOperationSignature.{u}) : SortedOperationSignature.{u} :=
  ⟨S.sorts,S.Sym × ℕ,fun f => S.arity f.1,fun f => S.positive f.1,
    fun f i => S.input f.1 i,fun f => S.output f.1⟩

def distinguishedInput (S : SortedOperationSignature.{u}) (f : S.Sym) : Fin (S.arity f) :=
  ⟨0,S.positive f⟩

section DuplicateGuest
variable {S : SortedOperationSignature.{u}} {a : Cardinal.{u}} (A : SortedSetCode (countableSignatureCopies S) a)

theorem duplicateGuest_size (ha : ℵ₀ ≤ a) (s : S.sorts) : Cardinal.mk (A.carrier s × ℕ) ≤ a := by
  rw [Cardinal.mk_prod,Cardinal.mk_nat,Cardinal.lift_uzero,Cardinal.lift_aleph0]
  exact (mul_le_mul' ((Cardinal.mk_subtype_le _).trans_eq (Cardinal.mk_ord_toType _)) ha)
    |>.trans_eq (Cardinal.mul_eq_self ha)

def duplicateGuestOp (f : S.Sym) (x : ∀ i, A.carrier (S.input f i) × ℕ) :
    A.carrier (S.output f) × ℕ :=
  let t := Nat.unpair (x (distinguishedInput S f)).2
  (A.operate (f,t.1) (fun i => (x i).1),t.2)

def duplicateGuestTransport (ha : ℵ₀ ≤ a) : SortedSetCode S a :=
  normalizedSortedSet (fun s => A.carrier s × ℕ)
    (fun s => ⟨(⟨(A.nonempty s).choose,(A.nonempty s).choose_spec⟩,0)⟩)
    (duplicateGuest_size A ha) (duplicateGuestOp A)
end DuplicateGuest

section DuplicateHost
variable {S : SortedOperationSignature.{u}} {b : Cardinal.{u}} (H : SortedSetCode S b)

theorem duplicateHost_size (hpow : b ^ ℵ₀ = b) (s : S.sorts) :
    Cardinal.mk (ℕ → H.carrier s) ≤ b := by
  rw [Cardinal.mk_arrow,Cardinal.mk_nat,Cardinal.lift_uzero,Cardinal.lift_aleph0]
  exact (Cardinal.power_le_power_right ((Cardinal.mk_subtype_le _).trans_eq
    (Cardinal.mk_ord_toType _))).trans_eq hpow

def duplicateHostOp (f : (countableSignatureCopies S).Sym) (x : ∀ i, ℕ → H.carrier (S.input f.1 i)) :
    ℕ → H.carrier (S.output f.1) :=
  fun k => H.operate f.1 (fun i => x i (if i = distinguishedInput S f.1 then Nat.pair f.2 k else 0))

def duplicateHostTransport (hpow : b ^ ℵ₀ = b) : SortedSetCode (countableSignatureCopies S) b :=
  normalizedSortedSet (fun s => ℕ → H.carrier s)
    (fun s => ⟨fun _ => ⟨(H.nonempty s).choose,(H.nonempty s).choose_spec⟩⟩)
    (duplicateHost_size H hpow) (duplicateHostOp H)
end DuplicateHost

theorem duplicate_transport_reads {S : SortedOperationSignature.{u}} {a b : Cardinal.{u}}
    (ha : ℵ₀ ≤ a) (hpow : b ^ ℵ₀ = b) (A : SortedSetCode (countableSignatureCopies S) a)
    (H : SortedSetCode S b) (h : SortedSetReceives (duplicateGuestTransport A ha) H) :
    SortedSetReceives A (duplicateHostTransport H hpow) := by
  obtain ⟨e,he⟩ := normalizedSortedSet_read _ _ (duplicateGuest_size A ha) (duplicateGuestOp A) H h
  let f (s : S.sorts) : A.carrier s ↪ (ℕ → H.carrier s) :=
    ⟨fun x k => e s (x,k),fun x y hxy => congrArg Prod.fst ((e s).injective (congrFun hxy 0))⟩
  refine into_normalizedSortedSet A _ _ (duplicateHost_size H hpow) (duplicateHostOp H) f ?_
  intro g x
  funext k
  let y (i : Fin (S.arity g.1)) : A.carrier (S.input g.1 i) × ℕ :=
    (x i,if i = distinguishedInput S g.1 then Nat.pair g.2 k else 0)
  have hy : Nat.unpair (y (distinguishedInput S g.1)).2 = (g.2,k) := by
    unfold y
    rw [ite_eq_left rfl,Nat.unpair_pair]
  have h' := he g.1 y
  change H.operate g.1 (fun i => e (S.input g.1 i) (y i)) =
    e (S.output g.1) (A.operate g x,k)
  change H.operate g.1 (fun i => e (S.input g.1 i) (y i)) =
    e (S.output g.1) (A.operate (g.1,(Nat.unpair (y (distinguishedInput S g.1)).2).1)
      (fun i => (y i).1),(Nat.unpair (y (distinguishedInput S g.1)).2).2) at h'
  rw [hy] at h'
  exact h'

theorem sorted_countable_duplication {S : SortedOperationSignature.{u}} {a b : Cardinal.{u}}
    (ha : ℵ₀ ≤ a) (hpow : b ^ ℵ₀ = b) (q : Cardinal.{u}) :
    SortedSetCover S a b q → SortedSetCover (countableSignatureCopies S) a b q :=
  cofinalAt_of_coding (fun A => duplicateGuestTransport A ha) (fun H => duplicateHostTransport H hpow)
    (fun A H => duplicate_transport_reads ha hpow A H) q

#print axioms sorted_countable_duplication
end
end IU.Root.Ch17.JointGroups
