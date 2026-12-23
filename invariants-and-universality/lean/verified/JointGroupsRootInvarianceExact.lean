module
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.OrderOfElement

@[expose] public section
open scoped commutatorElement
universe u v
namespace IU.Root.Ch17.JointGroups
variable {G : Type u} {H : Type v} [Group G] [Group H]

/-- The commutator subgroup is central, stated on its generators. -/
def ClassTwo (G : Type u) [Group G] : Prop :=
  ∀ x y z : G, Commute x ⁅y, z⁆

theorem commutator_of_two_roots (h : ClassTwo G) (n : ℕ) {u v r s : G}
    (hr : r ^ n = u) (hs : s ^ n = v) :
    ⁅r, v⁆ = ⁅u, s⁆ := by
  rw [← hs, ← (h s r s).commutatorElement_pow_right, (h r r s).commutatorElement_pow_left, hr]

def RatioAt (n a : ℕ) (u v w : G) : Prop :=
  ∃ r s t : G, r ^ n = u ∧ s ^ n = v ∧ t ^ n = w ∧
    orderOf ⁅r, v⁆ = n ∧ ⁅r, w⁆ = ⁅r, v⁆ ^ a

theorem RatioAt.all_roots {u v w : G} {n a : ℕ} (h : ClassTwo G)
    (hd : RatioAt n a u v w) (r' : G) (hr' : r' ^ n = u) :
    orderOf ⁅r', v⁆ = n ∧ ⁅r', w⁆ = ⁅r', v⁆ ^ a := by
  obtain ⟨r,s,t,hr,hs,ht,ho,hpow⟩ := hd
  have hv := (commutator_of_two_roots h n hr' hs).trans (commutator_of_two_roots h n hr hs).symm
  have hw := (commutator_of_two_roots h n hr' ht).trans (commutator_of_two_roots h n hr ht).symm
  rw [hv,hw]
  exact ⟨ho,hpow⟩

theorem RatioAt.map {u v w : G} {n a : ℕ} (f : G →* H) (hf : Function.Injective f)
    (hd : RatioAt n a u v w) : RatioAt n a (f u) (f v) (f w) := by
  obtain ⟨r,s,t,hr,hs,ht,ho,hpow⟩ := hd
  refine ⟨f r,f s,f t,?_,?_,?_,?_,?_⟩
  · simpa only [map_pow] using congrArg f hr
  · simpa only [map_pow] using congrArg f hs
  · simpa only [map_pow] using congrArg f ht
  · rw [← map_commutatorElement,orderOf_injective f hf,ho]
  · simpa only [map_commutatorElement,map_pow] using congrArg f hpow

theorem RatioAt.residue_unique {u v w : G} {n a b : ℕ} (h : ClassTwo G)
    (ha : a < n) (hb : b < n) (hA : RatioAt n a u v w) (hB : RatioAt n b u v w) :
    a = b := by
  obtain ⟨r,s,t,hr,hs,ht,ho,hpow⟩ := hA
  have he := (hB.all_roots h r hr).2
  exact pow_injOn_Iio_orderOf (by simpa only [Set.mem_Iio,ho] using ha)
    (by simpa only [Set.mem_Iio,ho] using hb) (hpow.symm.trans he)

theorem image_ratio_all_roots {u v w : G} {n a : ℕ} (f : G →* H) (hf : Function.Injective f)
    (h : ClassTwo H) (hd : RatioAt n a u v w) (r' : H) (hr' : r' ^ n = f u) :
    orderOf ⁅r', f v⁆ = n ∧ ⁅r', f w⁆ = ⁅r', f v⁆ ^ a :=
  (hd.map f hf).all_roots h r' hr'

#print axioms image_ratio_all_roots
#print axioms RatioAt.residue_unique
end IU.Root.Ch17.JointGroups
