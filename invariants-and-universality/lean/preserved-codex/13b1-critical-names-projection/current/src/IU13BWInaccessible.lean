import IU13BWCritical

/-! The critical point is itself inaccessible, and so remains
inaccessible after the very same small forcing. -/
namespace IU13B1.Large
open IU16410 IU16410.ZFCModel
variable {M : ZFCModel.{0}} {δ κ V H θ j N A B f l : M.obj}

theorem StrongBelow.small (s : StrongBelow M δ B κ) (d : Inaccessible M δ)
    (v : levels M δ V) (c : M.InfiniteCard κ) (k : M.mem κ δ)
    (a : M.mem A (M.app V κ)) : Small M κ A := by
  have no : ¬M.AtMost κ A := by
    rintro ⟨g,m,i⟩
    obtain ⟨R,r⟩ := M.relate A κ (M.env g)
      (fun t => ∀ z, M.atPair (t 2) z (t 0) → z = t 1) (by int16410)
    change M.Rel A κ R (fun x y => ∀ z, M.atPair g z x → z = y) at r
    obtain ⟨F,q,u⟩ := select r (fun x _ => by
      rcases Classical.em (∃ z, M.atPair g z x) with ⟨z,p⟩|h
      · refine ⟨z,(pair_domain m p).1,fun w t => i _ _ (pair_domain m t).1
          (pair_domain m p).1 ((map_at m t).trans (map_at m p).symm)⟩
      · have z : M.mem M.empty κ := c.2.elim (fun e => e.symm ▸ M.laws.infinity.1.1)
          (fun e => c.1.1.1 _ e _ M.laws.infinity.1.1)
        exact ⟨_,z,fun _ t => (h ⟨_,t⟩).elim⟩)
    obtain ⟨b,hb,t⟩ := s.bounds d v c k a q
    have z := m.2 _ hb
    have x := t _ z.1
    rw [← u _ z.1 _ z.2] at x
    exact not_self M _ x
  obtain ⟨b,_,hb,p⟩ := below_cardinal c.1 no
  exact ⟨b,hb,p⟩

theorem StrongBelow.critical (s : StrongBelow M δ B κ) (d : Inaccessible M δ)
    (v : levels M δ V) (c : M.Card κ) (o : M.mem M.omega κ) (k : M.mem κ δ) :
    Inaccessible M κ := by
  have i : M.InfiniteCard κ := ⟨c,.inr o⟩
  have sub := v.ordinals d.1.1 (below_top k)
  refine ⟨c,o,(regular_from_bounds c.1 (fun a ha f m => s.bounds d v i k (sub _ ha) m)).2,?_⟩
  intro a ha
  obtain ⟨b,hb,t⟩ := larger i ha
  apply s.small d v i k
  refine (v.2 _ (below_top k) _).mpr ⟨b,hb,?_⟩
  intro X hX
  refine (v.2 _ (below_top (d.1.1.1 _ k _ hb)) _).mpr ⟨a,t,?_⟩
  intro x hx
  exact v.ordinals d.1.1 (below_top (d.1.1.1 _ k _ ha)) _ ((M.laws.power_spec _ _).mp hX _ hx)

end IU13B1.Large
