import IUFragment
import IUOrdinal

/-!
# Extracting the von Neumann naturals from an inductive set

Only Infinity and one Separation instance are added to the ground list.
The empty preorder lets us use the syntax lemmas before constructing
the positive-code carrier.
-/

set_option autoImplicit false
namespace IU1082.Conventional
open IUActualGroundForcing IUActualGroundForcing.Membership ZFSet

def groundList : List Clause :=
  [.pairing, .unions, .power, .productSep, .graphs, .values, .flipped, .domain,
    .certificates, .sepWitness, .sepEq, .sepTable]

namespace Initial
def emptyTest (x : Tm) : Fm := A fun y => negation (member y x)
def follows (x y : Tm) : Fm :=
  A fun z => equiv (member z y) (either (equal z x) (member z x))

def infinity : Formula :=
  (E fun I => both (Eb I emptyTest) (Ab I fun x => Eb I (follows x))) 0

def finiteTest (x : Tm) : Fm :=
  both (Ab x fun y => Ab y fun z => member z x)
    (either (emptyTest x) (Eb x fun y => follows y x))

def finiteSep : Formula :=
  (A fun I => separate I fun x => both (finiteTest x) (Ab x finiteTest)) 0

def Zero (M e : ZFSet.{0}) : Prop := ∀ x ∈ M, x ∉ e
def Next (M a b : ZFSet.{0}) : Prop := ∀ z ∈ M, z ∈ b ↔ z = a ∨ z ∈ a
def Good (M a : ZFSet.{0}) : Prop :=
  (∀ y ∈ a, ∀ z ∈ y, z ∈ a) ∧ (Zero M a ∨ ∃ b ∈ a, Next M b a)

variable {M : ZFSet.{0}} (tr : M.IsTransitive)

include tr in
theorem empty_eq {e : ZFSet.{0}} (he : e ∈ M) (h : Zero M e) : e = ∅ :=
  ZFSet.ext fun x => ⟨fun hx => (h x (tr.mem_trans hx he) hx).elim,
    fun hx => (notMem_empty _ hx).elim⟩

include tr in
theorem succ_eq {a b : ZFSet.{0}} (ha : a ∈ M) (hb : b ∈ M)
    (h : Next M a b) : b = insert a a := by
  apply ZFSet.ext
  intro z
  rw [mem_insert_iff]
  refine ⟨fun hz => (h z (tr.mem_trans hz hb)).mp hz, fun hz => ?_⟩
  have hm : z ∈ M := hz.elim (fun he => he.symm ▸ ha) (fun h' => tr.mem_trans h' ha)
  exact (h z hm).mpr hz

theorem nat_step (n : ℕ) : nat (n+1) = insert (nat n) (nat n) := by
  rw [nat, Nat.cast_succ, Ordinal.toZFSet_add_one]
  rfl

theorem nat_good (n : ℕ) : Good M (nat n) ∧ ∀ z ∈ nat n, Good M z := by
  induction n with
  | zero =>
    have e : nat 0 = ∅ := by simp [nat]
    rw [e]
    exact ⟨⟨fun _ h => (notMem_empty _ h).elim, .inl fun x _ => notMem_empty x⟩,
      fun _ h => (notMem_empty _ h).elim⟩
  | succ n ih =>
    rw [nat_step]
    refine ⟨⟨?_, .inr ⟨_, mem_insert _ _, fun _ _ => mem_insert_iff⟩⟩, ?_⟩
    · intro y hy z hz
      rcases mem_insert_iff.mp hy with rfl | h
      · exact mem_insert_of_mem _ hz
      · exact mem_insert_of_mem _ (ih.1.1 _ h _ hz)
    · intro z hz
      rcases mem_insert_iff.mp hz with rfl | h
      · exact ih.1
      · exact ih.2 _ h

include tr in
theorem good_nat (x : ZFSet.{0}) (hx : x ∈ M) (h : Good M x ∧ ∀ z ∈ x, Good M z) :
    ∃ n, nat n = x := by
  induction x using ZFSet.inductionOn with
  | _ x ih =>
    rcases h.1.2 with he | ⟨y,hy,hn⟩
    · exact ⟨0, by rw [empty_eq tr hx he]; simp [nat]⟩
    · have hm := tr.mem_trans hy hx
      obtain ⟨k,hk⟩ := ih y hy hm ⟨h.2 y hy, fun z hz => h.2 _ (h.1.1 y hy z hz)⟩
      exact ⟨k+1, by rw [nat_step,hk,succ_eq tr hm hx hn]⟩

def emptyOrder (tr' : M.IsTransitive) (he : (∅ : ZFSet) ∈ M) : InternalForcing M where
  down := fun hy hx => tr'.mem_trans hx hy
  carrier := ∅
  orderCode := ∅
  carrier_mem := he
  order_mem := he
  order_sub := fun {_} h => (notMem_empty _ h).elim
  refl p := (notMem_empty _ p.property).elim
  trans := fun {_ _ _} h => (notMem_empty _ h).elim

include tr in
theorem empty_mem (h : infinity.Realize M []) : (∅ : ZFSet) ∈ M := by
  obtain ⟨I,_,⟨_,_,_,e,he,_,hz⟩,_⟩ := h
  have h0 : Zero M e := fun x hx hxe => hz _ hx ⟨x,hx,e,he,rfl,rfl,hxe⟩
  rwa [← empty_eq tr he h0]

end Initial

open Initial
def baseSentences : List Formula :=
  infinity :: finiteSep :: groundList.map Clause.code

theorem baseClosed (s : Formula) (hs : s ∈ baseSentences) : s.Scoped 0 := by
  rcases List.mem_cons.mp hs with rfl | h
  · decide
  rcases List.mem_cons.mp h with rfl | h
  · decide
  obtain ⟨c,_,rfl⟩ := List.mem_map.mp h
  exact c.closed

variable {M : ZFSet.{0}} (tr : M.IsTransitive) (h : ∀ s ∈ baseSentences, s.Realize M [])

include h in
theorem ground_of_base : ModelsGround M := by
  intro c
  apply h
  exact .tail _ (.tail _ (List.mem_map.mpr ⟨c,by cases c <;> simp [groundList],rfl⟩))

include tr h in
theorem omega_of_base : ZFSet.omega ∈ M := by
  have hI : infinity ∈ baseSentences := .head _
  have hS : finiteSep ∈ baseSentences := .tail _ (.head _)
  let P := emptyOrder tr (empty_mem tr (h _ hI))
  have sat := fun s hs => (realize_iff P ((ground_of_base h).base P) s
    (baseClosed s hs)).mp (h s hs)
  have hi : ∃ I ∈ M, (∃ e ∈ I, Zero M e) ∧ ∀ x ∈ I, ∃ y ∈ I, Next M x y := sat _ hI
  have sep : ∀ I ∈ M, ∃ w ∈ M, ∀ x ∈ M, x ∈ w ↔ x ∈ I ∧ Good M x ∧ ∀ z ∈ x, Good M z :=
    sat _ hS
  obtain ⟨I,hm,⟨e,he,he0⟩,hs⟩ := hi
  have memI (n : ℕ) : nat n ∈ I := by
    induction n with
    | zero =>
      rw [empty_eq tr (tr.mem_trans he hm) he0] at he
      simpa [nat] using he
    | succ n ih =>
      obtain ⟨y,hy,hn⟩ := hs _ ih
      rwa [nat_step, ← succ_eq tr (tr.mem_trans ih hm) (tr.mem_trans hy hm) hn]
  obtain ⟨w,hw,spec⟩ := sep I hm
  suffices w = ZFSet.omega by rwa [← this]
  rw [omega_eq_nat_range]
  refine ZFSet.ext fun x => ?_
  rw [ZFSet.mem_range]
  constructor
  · intro hx
    have hxM := tr.mem_trans hx hw
    exact good_nat tr x hxM ((spec x hxM).mp hx).2
  · rintro ⟨n,rfl⟩
    exact (spec _ (tr.mem_trans (memI n) hm)).mpr ⟨memI n,nat_good n⟩

end IU1082.Conventional
