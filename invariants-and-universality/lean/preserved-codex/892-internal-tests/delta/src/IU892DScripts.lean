import IU892DTree

/-! Restricting, extending and comparing model-internal scripts and words. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000

open FirstOrder Language
namespace IU.SmallTests
universe u
variable {M : Type u} [L.Structure M]

namespace BM
variable {w c r f g h q i j k m n x y z a b s t U W : M}

theorem sub_refl (x : M) : Sub x x := fun _ h => h
theorem sub_trans {x y z : M} (a : Sub x y) (b : Sub y z) : Sub x z := fun i h => b i (a i h)
theorem sub_read (h : Sub f g) (e : Get f i a) : Get g i a := by
  obtain ⟨p,hp,hf⟩ := e
  exact ⟨p,hp,h p hf⟩
theorem succ_le (h : Succ j i) : Sub i j := fun k hk => (h k).mpr (.inl hk)
theorem succ_hit (h : Succ j i) : i ∈ₘ j := (h i).mpr (.inr rfl)
theorem succ_eq (Z : ZF M) (a : Succ i k) (b : Succ j k) : i = j :=
  Z.ext fun x => (a x).trans (b x).symm
theorem succ_cases (Z : ZF M) (hw : Omega w) (hi : i ∈ₘ w) :
    EmptySet i ∨ ∃ k, k ∈ₘ w ∧ Succ i k :=
  hw.induct Z (fun e => EmptySet (e arg) ∨ ∃ k, k ∈ₘ e (param w) ∧ Succ (e arg) k)
    (by apply D.disj; apply D.EmptySet; apply D.ex; apply D.conj; apply D.atom; apply D.Succ)
    (fun _ h => .inl h) (fun i _ h s _ => .inr ⟨i,h,s⟩) i hi

theorem same_self (hf : MapTo f w w) (i : M) : SameAt f f i := fun _ _ a b => hf.single a b
theorem same_symm (h : SameAt f g i) : SameAt g f i := fun u v a b => (h v u b a).symm
theorem same_trans (hg : MapTo g w w) (hi : i ∈ₘ w) (a : SameAt f g i)
    (b : SameAt g h i) : SameAt f h i := by
  obtain ⟨k,hk⟩ := hg.total hi
  exact fun _ _ x y => (a _ _ x hk).trans (b _ _ hk y)
theorem ag_self (hf : MapTo f w w) (i : M) : AgreeBefore f f i := fun k _ => same_self hf k
theorem ag_symm (h : AgreeBefore f g i) : AgreeBefore g f i := fun _ e => same_symm (h _ e)
theorem ag_trans (Z : ZF M) (hw : Omega w) (hg : MapTo g w w) (hi : i ∈ₘ w)
    (a : AgreeBefore f g i) (b : AgreeBefore g h i) : AgreeBefore f h i :=
  fun k e => same_trans hg (hw.closed Z hi _ e) (a k e) (b k e)
theorem ag_le (h : AgreeBefore f g i) (hji : Sub j i) : AgreeBefore f g j :=
  fun k e => h k (hji _ e)
theorem ag_zero (hz : EmptySet z) (f g : M) : AgreeBefore f g z :=
  fun k hk => (hz k hk).elim

theorem restrict_script (Z : ZF M) (hf : MapTo f w b) (hi : Sub i w) :
    ∃ g, MapTo g i b ∧ Sub g f := by
  obtain ⟨g,hg,he⟩ := Z.makeMap i b (fun e => Get (e (par f)) (e fstV) (e sndV))
    (by apply D.Get) (by
      intro k hk
      obtain ⟨x,hx⟩ := hf.total (hi k hk)
      exact ⟨x,⟨hf.range hx,hx⟩,fun _ h => hf.single h.2 hx⟩)
  refine ⟨g,hg,fun p hp => ?_⟩
  obtain ⟨k,v,_,hop⟩ := hg.1.1 p hp
  exact (hop.read Z f).mp (he k v ⟨p,hop,hp⟩)

theorem pad (Z : ZF M) (hf : MapTo f i b) (hij : Sub i j) (ha : a ∈ₘ b) :
    ∃ g, MapTo g j b ∧ Sub f g := by
  obtain ⟨g,hg,he⟩ := Z.makeMap j b (fun e =>
    Get (e (par f)) (e fstV) (e sndV) ∨ ((¬ e fstV ∈ₘ e (par i)) ∧ e sndV = e (par a)))
    (by apply D.disj; apply D.Get; apply D.conj; apply D.neg; apply D.atom; apply D.eq) (by
      intro k _
      by_cases hk : k ∈ₘ i
      · obtain ⟨x,hx⟩ := hf.total hk
        exact ⟨x,⟨hf.range hx,.inl hx⟩,fun _ h =>
          h.2.elim (fun t => hf.single t hx) (fun t => (t.1 hk).elim)⟩
      · exact ⟨a,⟨ha,.inr ⟨hk,rfl⟩⟩,fun _ h =>
          h.2.elim (fun t => (hk (hf.1.domain t)).elim) And.right⟩)
  refine ⟨g,hg,fun p hp => ?_⟩
  obtain ⟨k,v,hk,hop⟩ := hf.1.1 p hp
  obtain ⟨u,hu⟩ := hg.total (hij _ hk)
  have hgu := (he k u hu).resolve_right (fun e => e.1 hk)
  have eq : u = v := hf.single hgu ⟨p,hop,hp⟩
  subst u
  exact (hop.read Z g).mp hu

theorem prefix_ag (hx : Graph x i) (hf : MapTo f w w) (hg : MapTo g w w)
    (hxf : Sub x f) (hxg : Sub x g) : AgreeBefore f g i := by
  intro k hk a b ha hb
  obtain ⟨u,hu⟩ := hx.2.1 k hk
  exact (hf.single ha (sub_read hxf hu)).trans (hg.single (sub_read hxg hu) hb)

theorem change_move (Z : ZF M) (hf : MapTo f w w) (hi : i ∈ₘ w) (ha : a ∈ₘ w) :
    ∃ g, MapTo g w w ∧ AgreeBefore f g i ∧ Get g i a := by
  obtain ⟨g,hg,he⟩ := Z.makeMap w w (fun e =>
      (e fstV = e (par i) ∧ e sndV = e (par a)) ∨
        ((¬ e fstV = e (par i)) ∧ Get (e (par f)) (e fstV) (e sndV)))
    (by apply D.disj; apply D.conj; apply D.eq; apply D.eq; apply D.conj
        apply D.neg; apply D.eq; apply D.Get) (by
      intro k hk
      by_cases e : k = i
      · exact ⟨a,⟨ha,.inl ⟨e,rfl⟩⟩,fun _ h => (h.2.resolve_right (fun h => h.1 e)).2⟩
      · obtain ⟨x,hx⟩ := hf.total hk
        exact ⟨x,⟨hf.range hx,.inr ⟨e,hx⟩⟩,fun _ h =>
          hf.single (h.2.resolve_left (fun h => e h.1)).2 hx⟩)
  refine ⟨g,hg,?_,?_⟩
  · intro j hj x y hx hy
    have ne : j ≠ i := fun e => Z.irrefl i (e ▸ hj)
    exact hf.single hx ((he j y hy).resolve_left (fun h => ne h.1)).2
  · obtain ⟨u,hu⟩ := hg.total hi
    have e : u = a := ((he i u hu).resolve_right (fun h => h.1 rfl)).2
    exact e ▸ hu

theorem word_compare (Z : ZF M) (hw : Omega w) (hs : Word s w) (ht : Word t w) :
    Sub s t ∨ Sub t s ∨ ∀ v, SingleVal v → Sub s v → ¬ Sub t v := by
  by_cases he : ∃ v, SingleVal v ∧ Sub s v ∧ Sub t v
  · obtain ⟨v,hv,hsv,htv⟩ := he
    obtain ⟨_,i,_,hi,hs'⟩ := hs
    obtain ⟨_,j,_,hj,ht'⟩ := ht
    rcases hw.trichotomy Z hi hj with e | e | e
    · exact .inl (prefixes_sub Z hs'.1 ht'.1 hv hsv htv (hw.transitive Z hj _ e))
    · subst j
      exact .inl (prefixes_sub Z hs'.1 ht'.1 hv hsv htv (sub_refl _))
    · exact .inr (.inl (prefixes_sub Z ht'.1 hs'.1 hv htv hsv (hw.transitive Z hi _ e)))
  · exact .inr (.inr (fun v hv a b => he ⟨v,hv,a,b⟩))

theorem lengthen (Z : ZF M) (hw : Omega w) (hs : Word s w) (hi : i ∈ₘ w) :
    ∃ t, Word t w ∧ Sub s t ∧ ∃ v, Get t i v := by
  obtain ⟨b,n,hb,hn,hm⟩ := id hs
  by_cases he : i ∈ₘ n
  · exact ⟨s,hs,sub_refl _,hm.total he⟩
  have hni : Sub n i := by
    rcases hw.trichotomy Z hn hi with h | h | h
    · exact hw.transitive Z hi _ h
    · subst n
      exact sub_refl _
    · exact (he h).elim
  obtain ⟨j,hj⟩ := Z.succ i
  obtain ⟨z,o,_,ho,hbo⟩ := id hb
  obtain ⟨t,ht,hst⟩ := pad Z hm (sub_trans hni (succ_le hj)) ((hbo z).mpr (.inl (succ_hit ho)))
  exact ⟨t,⟨b,j,hb,hw.1.2 i j hi hj,ht⟩,hst,ht.total (succ_hit hj)⟩

end BM
end IU.SmallTests
