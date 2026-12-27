import IU1772TagEvents
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 4600000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed
open IUActualGroundForcing ZFSet
variable {M D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {P : InternalForcing M}

/-! A target can be marked over the very same prefix. The only new
entry, when one is needed, is an outside tag at a fresh target. -/

namespace Inputs
variable (d : Inputs P n t j U F H)
include d

theorem outside_compatible (hz : z ∈ t) (ha : a ∈ letters t) (ea : pair j a ∈ f)
    (fresh : ¬ ∃ x ∈ insert t t, pair j (pair x z) ∈ f) :
    Two M P.carrier P.orderCode F H t p a (outside t z) ∧
      Two M P.carrier P.orderCode F H t p (outside t z) a := by
  have W := d.space
  have ht := d.vertices
  rcases shapes.mp ha with ⟨x,hx,w,hw,rfl⟩|⟨w,hw,rfl⟩
  · have ne : w ≠ z := by
      rintro rfl
      exact fresh ⟨_,mem_insert_of_mem _ hx,ea⟩
    exact ⟨(mixed_iff W ht hx hw hz).1.mpr ne,(mixed_iff W ht hx hw hz).2.mpr ne⟩
  · exact ⟨outside_pair ht (W.down ht hw) (W.down ht hz),
      outside_pair ht (W.down ht hz) (W.down ht hw)⟩

theorem legal_insert (hz : z ∈ t)
    (l : Legal P.carrier P.orderCode M U F H t j p f)
    (fresh : ¬ ∃ x ∈ insert t t, pair j (pair x z) ∈ f) :
    Legal P.carrier P.orderCode M U F H t j p (insert (pair j (outside t z)) f) := by
  have m := d.space.down d.vertices hz
  intro a ha e
  rcases mem_insert_iff.mp e with eq|old
  · rw [(pair_inj.mp eq).2]
    refine ⟨outside_ok d.vertices m,?_⟩
    intro b hb k
    rcases mem_insert_iff.mp k with eq'|prev
    · rw [(pair_inj.mp eq').2]
      exact outside_pair d.vertices m m
    exact (d.outside_compatible (p := p) hz hb prev fresh).2
  · have v := l a ha old
    refine ⟨v.1,?_⟩
    intro b hb k
    rcases mem_insert_iff.mp k with eq'|prev
    · rw [(pair_inj.mp eq').2]
      exact (d.outside_compatible (p := p) hz ha old fresh).1
    exact v.2 _ hb prev

variable (hd : D ∈ M) (dn : D ∈ n) (hi : i ∈ D) (reg : Regular M n)
include hd dn hi reg

theorem insert_outside (hz : z ∈ t) (m : pair p f ∈ d.next.carrier)
    (fresh : ¬ ∃ x ∈ insert t t, pair j (pair x z) ∈ f) :
    let g := insert (pair j (outside t z)) f
    pair p g ∈ d.next.carrier ∧ pair p g ∈ d.markedAt z ∧
    pair (pair p g) (pair p f) ∈ d.next.orderCode ∧
    pair (pair p f) (pair p g) ∉ d.next.orderCode := by
  intro g
  obtain ⟨hp,hf,l⟩ := d.carrier.mp m
  obtain ⟨sub,fm,sm⟩ := short_iff.mp hf
  have W := d.space
  have entry := W.pairing d.index (W.pairing d.vertices (W.down d.vertices hz))
  have new : pair j (outside t z) ∉ f := fun h => fresh ⟨t,mem_insert _ _,h⟩
  have h : pair p g ∈ d.next.carrier := by
    refine d.carrier.mpr ⟨hp,short_iff.mpr ⟨?_,insert_mem W entry fm,
      room W hd dn hi d.small reg sm entry new⟩,d.legal_insert hz l fresh⟩
    intro w hw
    rcases mem_insert_iff.mp hw with rfl|old
    · exact pair_mem_prod.mpr ⟨mem_singleton.mpr rfl,shapes.mpr (.inr ⟨_,hz,rfl⟩)⟩
    exact sub old
  exact ⟨h,d.markedAt_iff.mpr ⟨h,t,mem_insert _ _,mem_insert _ _⟩,
    (d.order h m).mpr ⟨P.refl ⟨_,hp⟩,fun _ e => mem_insert_of_mem _ e⟩,
    fun e => new (((d.order m h).mp e).2 (mem_insert _ _))⟩

theorem mark_same_prefix (hz : z ∈ t) (m : pair p f ∈ d.next.carrier) :
    ∃ g, (g = f ∨ g = insert (pair j (outside t z)) f) ∧
      pair p g ∈ d.markedAt z ∧ pair (pair p g) (pair p f) ∈ d.next.orderCode := by
  by_cases h : ∃ x ∈ insert t t, pair j (pair x z) ∈ f
  · exact ⟨f,.inl rfl,d.markedAt_iff.mpr ⟨m,h⟩,d.next.refl ⟨_,m⟩⟩
  obtain ⟨_,k,le,_⟩ := d.insert_outside hd dn hi reg hz m h
  exact ⟨_,.inr rfl,k,le⟩

theorem target_dense (hz : z ∈ t) :
    d.markedAt z ∈ M ∧ d.markedAt z ⊆ d.next.carrier ∧
      ∀ r : d.next.Conditions, ∃ s, d.next.le s r ∧ s.val ∈ d.markedAt z := by
  have sub : d.markedAt z ⊆ d.next.carrier := fun _ h => (mem_sep.mp h).1
  refine ⟨d.markedAt_mem hz,sub,?_⟩
  intro r
  obtain ⟨p,_,f,_,e,_⟩ := mem_pairSep.mp r.property
  have m : pair p f ∈ d.next.carrier := e ▸ r.property
  obtain ⟨g,_,marked,le⟩ := d.mark_same_prefix hd dn hi reg hz m
  refine ⟨⟨_,sub marked⟩,?_,marked⟩
  unfold InternalForcing.le
  rw [e]
  exact le

theorem has_target {G : Set d.next.Conditions} (hG : Generic d.next G) (hz : z ∈ t) :
    ∃ x ∈ insert t t, d.Marks G (pair x z) := by
  obtain ⟨m,s,h⟩ := d.target_dense hd dn hi reg hz
  obtain ⟨r,hr,e⟩ := hG.meets m s h
  obtain ⟨x,hx,k⟩ := (mem_sep.mp e).2
  exact ⟨x,hx,d.marks_iff.mpr ⟨r,hr,k⟩⟩

end Inputs

end MixedBV.Ground.Relative.Native.Signed
end
