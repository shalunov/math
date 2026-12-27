import IU1772ResolvePreserve
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 4800000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed
open IUActualGroundForcing ZFSet
variable {M D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {P : InternalForcing M}


namespace Fusion
variable {d h l s Z I B₀ : ZFSet.{u}}

/- The very same Lex and SumDomain predicates as the signed window.
Run the enumeration on the entire rectangle t × n. -/

def Unused (i f a : ZFSet.{u}) := ∀ j ∈ i, pair j a ∉ f
def TakeNext (M A i f a : ZFSet.{u}) :=
  Unused i f a ∧ ∀ b ∈ A, Lex M b a → ¬ Unused i f b

theorem next_defined (W : Space M) (ht : t ∈ M) (ha : A ∈ M) :
    Defined M t A (TakeNext M A) := by
  intro X xm
  have v := two ha ht
  exact relation W (W.prod ht xm) ha v _
    (splitTest W Slot.new.up
      (fun (w : ZFSet.{u} × ZFSet.{u} × ZFSet.{u}) i f => TakeNext M A i f w.1)
      ((Test.every W Slot.new.up
        (Test.edge W Slot.new Slot.new.up.up.up Slot.new.up).not).and
        (Test.every W (parameter v 0).up.up.up.up
          ((lexTest W Slot.new Slot.new.up.up.up).imp
            (Test.every W Slot.new.up.up
              (Test.edge W Slot.new Slot.new.up Slot.new.up.up).not).not))))

theorem lex_enum (W : Space M) (ht : Indexed M t) (init : Initial M t)
    (hn : n ∈ M) (ord : OrdinalSet n) (dn : D ∈ n) (idx : Indexed M (prod t n)) :
    ∃ f ∈ M, Governed t (prod t n) f (TakeNext M (prod t n)) := by
  refine recursive W ht.1 init.1 idx (next_defined W ht.1 idx.1) ?_
  intro i it f fm go
  have im := W.down ht.1 it
  have ex : ∃ x ∈ t, ∃ k ∈ n, Unused i f (pair x k) := by
    by_contra! h
    let R := pairSep (fun x j => pair j (pair x D) ∈ f) t i
    have v := two fm (W.down hn dn)
    have rm : R ∈ M := relation W ht.1 im v _
      (markTest W Slot.new Slot.new.up (parameter v 1).up.up (parameter v 0).up.up)
    apply init.2 i it
    refine thin_relation W ht.1 (indexed_part W ht init.1 it) rm ?_ ?_
    · intro x hx
      have m := h x hx D dn
      unfold Unused at m
      push Not at m
      obtain ⟨j,l,k⟩ := m
      exact ⟨j,l,rel_pair.mpr ⟨hx,l,k⟩⟩
    intro x y j k l
    obtain ⟨_,ji,xj⟩ := rel_pair.mp k
    exact (pair_inj.mp ((go.1.2 j ji).unique xj (rel_pair.mp l).2.2)).1
  obtain ⟨x,⟨xt,u,m⟩,_⟩ := init.1.least ex
  obtain ⟨k,⟨kn,v,l⟩,_⟩ := ord.least u
  refine ⟨_,pair_mem_prod.mpr ⟨xt,kn⟩,v,?_⟩
  intro b h r
  obtain ⟨y,yt,w,wn,rfl⟩ := mem_prod.mp h
  rcases (cmp_iff (φ := fun x y z w => x ∈ z ∨ (x = z ∧ y ∈ w))
      (W.down ht.1 yt) (W.down hn wn) (W.down ht.1 xt) (W.down hn kn)).mp r with e|⟨rfl,e⟩
  · exact fun unused => m _ e ⟨w,wn,unused⟩
  exact l _ e

theorem ordered_index
    (go : Governed t A f (TakeNext M A)) (ja : pair j a ∈ f) (ba : b ∈ A)
    (lt : Lex M b a) : ∃ i ∈ j, pair i b ∈ f := by
  have h := (go.2 _ (pair_mem_prod.mp (go.1.1 ja)).1 _ ja).2 _ ba lt
  unfold Unused at h
  push Not at h
  obtain ⟨i,k,e⟩ := h
  exact ⟨i,k,(part_pair.mp e).1⟩

theorem enum_inj (ot : OrdinalSet t) (go : Governed t A f (TakeNext M A)) :
    Injects t A f := by
  refine ⟨go.1,?_⟩
  intro i j a p q
  obtain ⟨it,ha⟩ := pair_mem_prod.mp (go.1.1 p)
  have jt := (pair_mem_prod.mp (go.1.1 q)).1
  rcases ot.2.2 _ it _ jt with k|k|k
  · exact ((go.2 _ jt _ q).1 _ k (part_pair.mpr ⟨p,k,ha⟩)).elim
  · exact k
  exact ((go.2 _ it _ p).1 _ k (part_pair.mpr ⟨q,k,ha⟩)).elim

end Fusion

end MixedBV.Ground.Relative.Native.Signed
end
