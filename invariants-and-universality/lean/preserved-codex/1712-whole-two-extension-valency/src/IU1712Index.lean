import IU1712Producers
import IU1772ResolveRecursion
/-!
Boundary-of-Universality, uni:val:B.  The index is witnessed by a ground
order isomorphism with the smaller infinite initial ordinals.  Size of the
sum is measured by a ground bijection on a disjoint union.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 3000000
noncomputable section
universe u
namespace IU1712.Pairing
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
open MixedBV.Ground.Relative.Native Signed Fusion
variable {M N D L V S T E J a O K f g x y z : ZFSet.{u}}

/-- The infinite initial ordinals strictly below L have order type a. -/
def AlephAt (M a L : ZFSet.{u}) : Prop :=
  OrdinalSet a ∧ Relative.Infinite M L ∧ ∃ f ∈ M, Injects a L f ∧
    (∀ t ∈ L, Relative.Infinite M t ↔ ∃ i ∈ a, pair i t ∈ f) ∧
    ∀ i ∈ a, ∀ j ∈ a, ∀ s ∈ L, ∀ t ∈ L, pair i s ∈ f → pair j t ∈ f → (i ∈ j ↔ s ∈ t)

def taggedSum (a O : ZFSet.{u}) := prod {∅} a ∪ prod {{∅}} O

/-- O will be the internal omega, so this compares |a| + aleph-zero with L. -/
def SumBelow (M a O L : ZFSet.{u}) :=
  ∃ k ∈ L, Initial M k ∧ EqualSize M (taggedSum a O) k

theorem small_index (W : Space M) (lm : L ∈ M) (am : a ∈ M) (om : O ∈ M)
    (em : (∅ : ZFSet.{u}) ∈ M) (idx : AlephAt M a L) (sm : SumBelow M a O L) :
    a ∈ L := by
  obtain ⟨k,kl,_,f,fm,inj,_⟩ := sm
  have im := idx.2.1.1
  have u := singleton_mem W em
  have tm : taggedSum a O ∈ M := W.union (W.prod u am) (W.prod (singleton_mem W u) om)
  have no (h : L ⊆ a) : False := by
    let R := pairSep (fun i p => p = pair ∅ i) L (taggedSum a O)
    have v := two em lm
    have rm : R ∈ M := relation W lm tm v _
      (Test.pairIs W (parameter v 0).up.up Slot.new.up Slot.new)
    apply im.2 _ kl
    refine compose_injections W lm tm (W.down lm kl) ⟨_,rm,⟨rel_sub,?_⟩,?_⟩ ⟨_,fm,inj⟩
    · intro i il
      exact ⟨pair ∅ i,rel_pair.mpr ⟨il,mem_union.mpr
        (.inl (pair_mem_prod.mpr ⟨mem_singleton.mpr rfl,h il⟩)),rfl⟩,
        fun _ e => (rel_pair.mp e).2.2⟩
    intro i j p h₁ h₂
    exact (pair_inj.mp ((rel_pair.mp h₁).2.2.symm.trans (rel_pair.mp h₂).2.2)).2
  exact ord_cut idx.1 im.1 ((comparable idx.1 im.1).resolve_right no)
    (fun e => no (e ▸ (show a ⊆ a from fun _ k => k)))

theorem aleph_preserved (W : Space M) (lm : L ∈ M) (incl : M ⊆ N)
    (p : Preserves M N) (idx : AlephAt M a L) : AlephAt N a L := by
  obtain ⟨o,i,f,fm,q,h,m⟩ := idx
  refine ⟨o,⟨(p.1 _ lm).mp i.1,i.2⟩,_,incl fm,q,?_,m⟩
  intro t l
  exact (and_congr_left' (p.1 t (W.down lm l)).symm).trans (h t l)

theorem single {A B : ZFSet.{u}} (h : IsFunc A B f) (p : pair x y ∈ f)
    (q : pair x z ∈ f) : y = z := by
  obtain ⟨_,_,u⟩ := h.2 _ (pair_mem_prod.mp (h.1 p)).1
  exact (u _ p).trans (u _ q).symm

/-- Invert the shorter enumeration on the range of a purported length-L
enumeration.  This injection must itself belong to the model. -/
theorem nonfixed (W : Space M) (lm : L ∈ M) (al : a ∈ L) (idx : AlephAt M a L) :
    ¬ Fixed M L := by
  obtain ⟨_,i,f,fm,e,r,_⟩ := idx
  rintro ⟨g,gm,q,t,_⟩
  let R := pairSep (fun x j => ∃ y ∈ L, pair x y ∈ g ∧ pair j y ∈ f) L a
  have v := (two gm fm).cons lm
  have rm : R ∈ M := relation W lm (W.down lm al) v _
    (Test.someIn W (parameter v 0).up.up
      ((Test.edge W Slot.new.up.up Slot.new (parameter v 1).up.up.up).and
        (Test.edge W Slot.new.up Slot.new (parameter v 2).up.up.up)))
  apply i.1.2 _ al
  refine ⟨_,rm,⟨rel_sub,?_⟩,?_⟩
  · intro x xl
    obtain ⟨y,h,_⟩ := q.1.2 x xl
    have yl := (pair_mem_prod.mp (q.1.1 h)).2
    obtain ⟨j,k,l⟩ := (r _ yl).mp ((t _ yl).mpr ⟨_,xl,h⟩)
    refine ⟨j,rel_pair.mpr ⟨xl,k,_,yl,h,l⟩,?_⟩
    intro j' w
    obtain ⟨y',_,g',f'⟩ := (rel_pair.mp w).2.2
    obtain rfl := single q.1 h g'
    exact e.2 _ _ _ f' l
  intro x x' j p b
  obtain ⟨y,_,g₁,f₁⟩ := (rel_pair.mp p).2.2
  obtain ⟨y',_,g₂,f₂⟩ := (rel_pair.mp b).2.2
  obtain rfl := single e.1 f₁ f₂
  exact q.2 _ _ _ g₁ g₂

end IU1712.Pairing
end
