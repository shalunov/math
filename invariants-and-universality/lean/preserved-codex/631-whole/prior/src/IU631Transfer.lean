import IU631Discard

open IU823
open ZFSet (pair)
open InvariantsUniversality.Chapter6.Thinning (E0)
noncomputable section
namespace IU631
open scoped Classical
set_option maxHeartbeats 1000000
universe u v
variable {M : U} {Z : TransitiveZF M} {α : Type u} {β : Type v}
variable {A : Box Z α} {B : Box Z β} {n : ℕ}

variable {κ : Ordinal.{0}} {h : κ.toZFSet ∈ M} {b : Tag κ → ℕ} {w : U}

def slotIndex (x : ℕ × Bool) := Nat.pair x.1 x.2.toNat
def chartIndex (p : Chart) :=
  Nat.pair (slotIndex (p.slot 0)) (Nat.pair (slotIndex (p.slot 1))
    (Nat.pair (slotIndex (p.slot 2)) (p.mark.elim 0 Nat.succ)))

def Joint (T : ∀ p : Chart, Cover Z p) :=
  D (((N Z).prod (N Z)).prod ((N Z).prod (N Z))) (fun x =>
    ∃ p, chartIndex p = x.1.1 ∧ cylinder p x.2.1 x.2.2 ⊆ (T p).opens x.1.2)

def Unified (Z : TransitiveZF M) (S : ∀ p : Chart, Set (Slots p → RealM M)) :=
  (∀ p, NullChart Z p (S p)) →
    ∃ T : ∀ p : Chart, Cover Z p, Joint T ∧ ∀ p, ∀ x ∈ S p,
      ¬ ∀ j, (fun a => (x a).val) ∈ (T p).opens j

def Realizes (Z : TransitiveZF M) :=
  ∀ T : ∀ p : Chart, Cover Z p, Joint T → ∃ R : RowsIn Z, Passes R T

theorem avoid (hb : Num (K Z h) b) (z : QuotM M)
    (uniform : Unified Z (fun p => ⋃ s, fiber Z h b w p s z)) (realize : Realizes Z)
    (small : ∀ p, NullChart Z p (⋃ s, fiber Z h b w p s z))
    {S : Set (Tag κ)} (hs : Full (K Z h) S) :
    ∃ A, Full (X Z h) A ∧ ∀ t : Fin 3 → QuotM M × Tag κ, Function.Injective t →
      (∀ i, t i ∈ A) → ∀ y, edge w (graph (X Z h) t) ((X Z h).c (z,y)) →
      (∀ i, (t i).2 ∈ S) ∧ ∀ i, b (t i).2 = b (t 0).2 := by
  obtain ⟨T,joint,ht⟩ := uniform small
  obtain ⟨R,hR⟩ := realize T joint
  refine ⟨R.image b S,R.full hb hs,?_⟩
  intro t inj sub y ey
  refine ⟨fun i => (sub i).1,?_⟩
  by_contra mix
  let s := fun i => (t i).2
  have ex (i : Fin 3) : ∃ x : RealM M, R.lift (b (s i)) (q x) = (t i).1 := by
    obtain ⟨u,hu⟩ := (sub i).2
    obtain ⟨x,rfl⟩ := q_onto M u
    exact ⟨x,hu⟩
  choose x hx using ex
  obtain ⟨p,u,row,rep,trigger⟩ := arrange (b ∘ s) mix x
  let v := fun a : Slots p => R.row a.val.1 (u a.val.2 a.val.1)
  have eq : shownTuple p s v = t := by
    funext i
    refine Prod.ext ?_ rfl
    change q (R.row (p.slot i).1 (u (p.slot i).2 (p.slot i).1)) = (t i).1
    rw [row,← R.rep,rep]
    exact hx i
  apply ht p v _ (fun j => hR p j u trigger)
  apply Set.mem_iUnion.mpr
  exact ⟨s,mix,row,eq.symm ▸ inj,y,by rw [eq]; exact ey⟩

theorem mixedTransfer (hb : Num (K Z h) b) (d : Tag κ)
    (hw : Witness (X Z h) 3 (graph (X Z h)) w)
    (unc : UncountableIn (K Z h))
    (z : QuotM M)
    (uniform : Unified Z (fun p => ⋃ s, fiber Z h b w p s z)) (realize : Realizes Z)
    (small : ∀ p, NullChart Z p (⋃ s, fiber Z h b w p s z)) :
    ∃ f, Criterion Z h 3 b f := by
  obtain ⟨f,hf,read⟩ := readBack hb d hw
  refine ⟨f,hf,?_⟩
  intro S hs y
  obtain ⟨dt,dk⟩ := retainD hb hs
  obtain ⟨_,subT,big⟩ := discardSmall unc hs dt dk lostKey
  obtain ⟨A,ha,hit⟩ := avoid hb z uniform realize small big
  obtain ⟨t,inj,sub,e⟩ := hw.2 A ha (z,y)
  obtain ⟨ts,equal⟩ := hit t inj sub y e
  obtain ⟨s,good,ss,pos⟩ := retainedPad (b:=b) (S:=S) (fun i => (t i).2) (fun i => subT (ts i)) equal
  obtain ⟨x,hx⟩ := read s good t inj pos _ e
  exact ⟨x,s,good,ss,hx⟩

end IU631
