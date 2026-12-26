import Stalk1645
import Mathlib.Algebra.Group.Subgroup.Pointwise

/-! The globally typed sections suffice to transfer the identities.
For laws about the derived subgroup, lift each ordinary finite word
to a finite word in global representatives before passing to the filter. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1645.Stalk
open Cardinal IU1631 IU1632
open scoped Classical commutatorElement
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {a : Cardinal.{u}}
variable {G : GroupName B a} (h : G.Laws ⊤) (U : Ultra B)

theorem commSection {x y : Val B a} (hx : G.has ⊤ x) (hy : G.has ⊤ y) :
    G.has ⊤ (G.comm x y) ∧ map h U (G.comm x y) = ⁅map h U x, map h U y⁆ := by
  have hm := h.mul_mem ⊤ le_rfl x y hx hy
  have hi := h.inv_mem ⊤ le_rfl x hx
  have hj := h.inv_mem ⊤ le_rfl y hy
  have ht := h.mul_mem ⊤ le_rfl _ _ hm hi
  refine ⟨h.mul_mem ⊤ le_rfl _ _ ht hj, ?_⟩
  rw [GroupName.comm, map_mul h U ht hj, map_mul h U hm hi, map_mul h U hx hy,
    map_inv h U hx, map_inv h U hy]
  rfl

theorem powSection {x : Val B a} (hx : G.has ⊤ x) (n : ℕ) :
    G.has ⊤ (G.power x n) ∧ map h U (G.power x n) = map h U x ^ n := by
  induction n with
  | zero => exact ⟨h.unit_mem, (map_unit h U).trans (pow_zero _).symm⟩
  | succ n ih =>
    refine ⟨h.mul_mem ⊤ le_rfl _ _ ih.1 hx, ?_⟩
    rw [GroupName.power, map_mul h U ih.1 hx, ih.2, pow_succ]

theorem groundTwo (ht : G.classTwo ⊤) : GroundTwo (Stalk h U) := by
  intro x y z
  obtain ⟨x,hx,rfl⟩ := exists_rep h U x
  obtain ⟨y,hy,rfl⟩ := exists_rep h U y
  obtain ⟨z,hz,rfl⟩ := exists_rep h U z
  obtain ⟨hc,he⟩ := commSection h U hx hy
  rw [← he, ← map_mul h U hc hz, ← map_mul h U hz hc]
  exact (map_eq h U (h.mul_mem ⊤ le_rfl _ _ hc hz) (h.mul_mem ⊤ le_rfl _ _ hz hc)).mp
    (U.up (ht ⊤ le_rfl x y z hx hy hz) U.top)

theorem exponent {n : ℕ} (he : G.exponent ⊤ n) (x : Stalk h U) : x ^ n = 1 := by
  obtain ⟨x,hx,rfl⟩ := exists_rep h U x
  obtain ⟨hp,heq⟩ := powSection h U hx n
  rw [← heq, ← map_unit h U]
  exact (map_eq h U hp h.unit_mem).mp (U.up (he ⊤ le_rfl x hx) U.top)

def WordRep (z : Stalk h U) : Prop :=
  ∃ l : List (Val B a × Val B a), (∀ t ∈ l, G.has ⊤ t.1 ∧ G.has ⊤ t.2) ∧
    G.has ⊤ (G.word l) ∧ map h U (G.word l) = z

theorem wordCons (x y : Stalk h U) {z : Stalk h U} (hz : WordRep h U z) :
    WordRep h U (⁅x,y⁆ * z) := by
  obtain ⟨x,hx,rfl⟩ := exists_rep h U x
  obtain ⟨y,hy,rfl⟩ := exists_rep h U y
  obtain ⟨l,hl,hm,rfl⟩ := hz
  obtain ⟨hc,he⟩ := commSection h U hx hy
  refine ⟨(x,y) :: l, ?_, h.mul_mem ⊤ le_rfl _ _ hc hm, ?_⟩
  · intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact ⟨hx,hy⟩
    · exact hl t ht
  · rw [GroupName.word, map_mul h U hc hm, he]

theorem derivedSection (x : Stalk h U) (hx : x ∈ commutator (Stalk h U)) :
    ∃ y, G.derived ⊤ y ∧ map h U y = x := by
  have hw : WordRep h U x := by
    rw [commutator_eq_closure] at hx
    induction hx using Subgroup.closure_induction_left with
    | one => exact ⟨[], fun _ ht => False.elim (List.not_mem_nil ht), h.unit_mem, map_unit h U⟩
    | mul_left t ht z _ ih =>
      obtain ⟨u,v,rfl⟩ := ht
      exact wordCons h U u v ih
    | inv_mul_cancel t ht z _ ih =>
      obtain ⟨u,v,rfl⟩ := ht
      rw [commutatorElement_inv]
      exact wordCons h U v u ih
  obtain ⟨l,hl,hm,he⟩ := hw
  refine ⟨G.word l, ⟨hm,?_⟩, he⟩
  intro t ht hp
  refine ⟨t,le_rfl,hp,l,fun w hw => ?_, ?_⟩
  · exact ⟨ht.trans (hl w hw).1,ht.trans (hl w hw).2⟩
  · rw [Index.agree_self]
    exact ht

theorem derivedExponent {n : ℕ} (he : G.derivedExponent ⊤ n) (x : Stalk h U)
    (hcx : x ∈ commutator (Stalk h U)) : x ^ n = 1 := by
  obtain ⟨x,hx,rfl⟩ := derivedSection h U x hcx
  obtain ⟨hp,heq⟩ := powSection h U hx.1 n
  rw [← heq, ← map_unit h U]
  exact (map_eq h U hp h.unit_mem).mp (U.up (he ⊤ le_rfl x hx) U.top)

private theorem splitJoin {s t : B} (hst : U.holds (s ⊔ t)) : U.holds s ∨ U.holds t := by
  refine or_iff_not_imp_left.mpr fun hs => (U.imp sᶜ t).mp ?_ ((U.neg s).mpr hs)
  rwa [compl_compl]

theorem smallDerived (hs : G.smallDerived ⊤) (x y : Stalk h U)
    (hcx : x ∈ commutator (Stalk h U)) (hcy : y ∈ commutator (Stalk h U)) :
    x = 1 ∨ y = 1 ∨ x = y := by
  obtain ⟨x,hx,rfl⟩ := derivedSection h U x hcx
  obtain ⟨y,hy,rfl⟩ := derivedSection h U y hcy
  rw [← map_unit h U, ← map_eq h U hx.1 h.unit_mem, ← map_eq h U hy.1 h.unit_mem,
    ← map_eq h U hx.1 hy.1, ← or_assoc]
  exact (splitJoin U (U.up (hs ⊤ le_rfl x y hx hy) U.top)).imp (splitJoin U) id

theorem groundLaw {L : Law} (hl : L.holds ⊤ G) : GroundLaw L (Stalk hl.1 U) := by
  cases L with
  | two => exact groundTwo hl.1 U hl.2
  | exponent n hn => exact ⟨groundTwo hl.1 U hl.2.1, exponent hl.1 U hl.2.2⟩
  | derived n hn => exact ⟨groundTwo hl.1 U hl.2.1, derivedExponent hl.1 U hl.2.2⟩
  | small b => exact ⟨smallDerived hl.1 U hl.2.1, fun hb => exponent hl.1 U (hl.2.2 hb)⟩

end IU1645.Stalk
end

#print axioms IU1645.Stalk.derivedSection
#print axioms IU1645.Stalk.groundLaw
