import IU1083Computable

/-! Collect partial solutions, take their union, and insert the root.
The union is legitimate because any two solutions agree on intersections. -/
noncomputable section
namespace IU1083.FO.Compute
open IU1082 IUActualGroundForcing ZFSet
variable {M T F H a b c Y : Z}

theorem unique (f : Computation T F) (g : Computation T H)
    (a b c : Z) (u : pair a b ∈ F) (v : pair a c ∈ H) : b = c := by
  apply ZFSet.ext
  intro z
  rw [f.step _ _ u,g.step _ _ v]
  constructor
  · rintro ⟨x,p,hx,hp,e⟩
    obtain ⟨y,hy⟩ := g.down _ _ v _ _ hx hp
    exact ⟨x,p,hx,hp,(unique f g x z y e hy).symm ▸ hy⟩
  · rintro ⟨x,p,hx,hp,e⟩
    obtain ⟨y,hy⟩ := f.down _ _ u _ _ hx hp
    exact ⟨x,p,hx,hp,(unique f g x y z hy e) ▸ hy⟩
termination_by a.rank
decreasing_by all_goals exact child_rank hx

theorem merge (h : ∀ F ∈ Y, Computation T F) : Computation T (sUnion Y) where
  down a b e u p k hp := by
    obtain ⟨F,hf,he⟩ := mem_sUnion.mp e
    obtain ⟨v,hv⟩ := (h F hf).down a b he u p k hp
    exact ⟨v,mem_sUnion.mpr ⟨F,hf,hv⟩⟩
  step a b e z := by
    obtain ⟨F,hf,he⟩ := mem_sUnion.mp e
    rw [(h F hf).step a b he]
    constructor
    · rintro ⟨u,p,hu,hp,k⟩
      exact ⟨u,p,hu,hp,mem_sUnion.mpr ⟨F,hf,k⟩⟩
    · rintro ⟨u,p,hu,hp,k⟩
      obtain ⟨H,hH,ht⟩ := mem_sUnion.mp k
      obtain ⟨v,hv⟩ := (h F hf).down a b he u p hu hp
      exact ⟨u,p,hu,hp,unique (h F hf) (h H hH) u v z hv ht ▸ hv⟩

theorem attach (h : Computation T F)
    (d : ∀ u, child T a u → ∃ v, pair u v ∈ F)
    (e : ∀ z, z ∈ b ↔ output T a F z) : Computation T (insert (pair a b) F) := by
  have fresh {x z : Z} (g : ∃ v, pair x v ∈ F)
      (k : pair x z ∈ insert (pair a b) F) : pair x z ∈ F := by
    rcases mem_insert_iff.mp k with k|k
    · obtain ⟨rfl,rfl⟩ := pair_inj.mp k
      obtain ⟨v,hv⟩ := g
      have eq : v = z := by
        apply ZFSet.ext
        intro y
        rw [h.step _ _ hv,e]
        exact ⟨fun ⟨u,p,t,s,j⟩ => ⟨u,⟨p,s,t⟩,j⟩,
          fun ⟨u,⟨p,s,t⟩,j⟩ => ⟨u,p,t,s,j⟩⟩
      exact eq ▸ hv
    · exact k
  constructor
  · intro x y k u p hu hp
    suffices r : ∃ v, pair u v ∈ F from
      ⟨_,mem_insert_of_mem _ r.choose_spec⟩
    rcases mem_insert_iff.mp k with k|k
    · obtain ⟨rfl,rfl⟩ := pair_inj.mp k
      exact d u ⟨p,hp,hu⟩
    · exact h.down _ _ k u p hu hp
  · intro x y k z
    rcases mem_insert_iff.mp k with k|k
    · obtain ⟨rfl,rfl⟩ := pair_inj.mp k
      rw [e]
      exact ⟨fun ⟨u,⟨p,hp,hu⟩,t⟩ => ⟨u,p,hu,hp,mem_insert_of_mem _ t⟩,
        fun ⟨u,p,hu,hp,t⟩ => ⟨u,⟨p,hp,hu⟩,fresh (d u ⟨p,hp,hu⟩) t⟩⟩
    · rw [h.step _ _ k]
      exact ⟨fun ⟨u,p,hu,hp,t⟩ => ⟨u,p,hu,hp,mem_insert_of_mem _ t⟩,
        fun ⟨u,p,hu,hp,t⟩ => ⟨u,p,hu,hp,fresh (h.down _ _ k _ _ hu hp) t⟩⟩

theorem recursive : ∀ᶠ M in finiteZFC,
    ∀ T ∈ M, ∀ a ∈ M, ∃ F ∈ M, Computation T F ∧ ∃ b ∈ M, pair a b ∈ F := by
  filter_upwards [basic,ground,collected,evaluated] with M B g collect step T ht a
  induction a using (InvImage.wf (fun x : Z => x.rank) wellFounded_lt).induction with
  | h a ih =>
    intro ha
    obtain ⟨Y,hy,k,s⟩ := collect _ ht _ (FO.child_mem ha g)
    have hf := g.sUnion hy
    have d (u : Z) (hu : child T a u) : ∃ v, pair u v ∈ sUnion Y := by
      obtain ⟨p,_,h⟩ := hu
      have huM := (components B.trans ha h).1
      obtain ⟨F,hF,_,v,_,hv⟩ := s u (child_bound h) (ih u (child_rank h) huM)
      exact ⟨v,mem_sUnion.mpr ⟨_,hF,hv⟩⟩
    obtain ⟨b,hb,e⟩ := step _ ht _ ha _ hf
    have hi : insert (pair a b) (sUnion Y) ∈ M := by
      have eq : insert (pair a b) (sUnion Y) = ({pair a b} : Z) ∪ sUnion Y := by
        ext z
        rw [mem_insert_iff,mem_union,mem_singleton]
      rw [eq]
      exact g.union (g.singleton (g.pair ha hb)) hf
    exact ⟨_,hi,attach (merge k) d e,b,hb,mem_insert _ _⟩

end IU1083.FO.Compute
