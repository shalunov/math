import IU1772ThinRoot
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Thin
open IUActualGroundForcing ZFSet
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {d h l s Z I B₀ : ZFSet.{u}}
variable {P : InternalForcing M}


def Overlap (a f b g k : ZFSet.{u}) :=
  (∀ x ∈ a, x ∈ b → ∀ y ∈ k, pair x y ∈ f ↔ pair x y ∈ g) ∧
  (∀ x w y, pair x y ∈ f → pair w y ∈ g → y ∈ k) ∧
  (∀ x ∈ a, ∀ w ∈ a, x ≠ w → ∀ y, pair x y ∈ g → pair w y ∈ g → y ∈ k)

theorem union_lock (_hf : Tier M e t n a f) (hg : Tier M e t n b g)
    (r : Overlap a f b g k) : Lock (a ∪ b) (f ∪ g) a f := by
  have take (x) (h : x ∈ a) (y) (l : y ∈ k) (u : pair x y ∈ g) : pair x y ∈ f :=
    (r.1 _ h (pair_mem_prod.mp (hg.2.1 u)).1 y l).mpr u
  refine ⟨fun _ h => mem_union.mpr (.inl h),fun _ h => mem_union.mpr (.inl h),?_⟩
  intro x h w m ne y
  refine ⟨?_,fun ⟨u,v⟩ => ⟨mem_union.mpr (.inl u),mem_union.mpr (.inl v)⟩⟩
  rintro ⟨u,v⟩
  rcases mem_union.mp u with i|i <;> rcases mem_union.mp v with j|j
  · exact ⟨i,j⟩
  · exact ⟨i,take _ m _ (r.2.1 _ _ _ i j) j⟩
  · exact ⟨take _ h _ (r.2.1 _ _ _ j i) i,j⟩
  have l := r.2.2 _ h _ m ne _ i j
  exact ⟨take _ h _ l i,take _ m _ l j⟩

theorem tier_union (W : Space M) (hn : n ∈ M) (reg : Regular M n)
    (am : a ∈ M) (bm : b ∈ M) (u : Tier M e t n a f) (v : Tier M e t n b g) :
    Tier M e t n (a ∪ b) (f ∪ g) := by
  refine ⟨fun _ k => (mem_union.mp k).elim (fun l => u.1 l) (fun l => v.1 l),
    ?_,small_union W hn reg am bm u.2.2.1 v.2.2.1,?_⟩
  · intro p h
    rcases mem_union.mp h with h|h
    · obtain ⟨x,l,y,m,rfl⟩ := mem_prod.mp (u.2.1 h)
      exact pair_mem_prod.mpr ⟨mem_union.mpr (.inl l),m⟩
    obtain ⟨x,l,y,m,rfl⟩ := mem_prod.mp (v.2.1 h)
    exact pair_mem_prod.mpr ⟨mem_union.mpr (.inr l),m⟩
  intro j h
  obtain ⟨m,l⟩ := u.2.2.2 _ h
  obtain ⟨p,q⟩ := v.2.2.2 _ h
  have eq : payload t (f ∪ g) j = payload t f j ∪ payload t g j := by
    apply ZFSet.ext
    intro x
    rw [payload_iff,mem_union,mem_union,payload_iff,payload_iff,and_or_left]
  rw [eq]
  exact ⟨W.union m p,small_union W hn reg m p l q⟩

def CommonTop (a f b g : ZFSet.{u}) := ∃ c h, Lock c h a f ∧ Lock c h b g

theorem bound_locked (w : CommonTop a f b g) (l : ∀ x y, pair x y ∈ g → y ∈ k)
    (sub : d ⊆ f) (m : x ∈ b) (p : v ∈ b) (ne : x ≠ v)
    (i : pair x y ∈ d) (j : pair v y ∈ d) : y ∈ k := by
  obtain ⟨_,_,u,r⟩ := w
  exact l _ _ (((r.2.2 _ m _ p ne _).mp ⟨u.2.1 (sub i),u.2.1 (sub j)⟩).1)

end MixedBV.Ground.Relative.Native.Signed.Fusion.Thin
end
