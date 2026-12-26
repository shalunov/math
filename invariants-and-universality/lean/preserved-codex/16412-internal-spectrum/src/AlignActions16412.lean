import RegularCopies16412

/-! A free action of a countable group on K has K orbits. Match
transversals to conjugate two actions by a single internal permutation. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
universe u
namespace IU16410.Spectrum
open ZFCModel
variable {M : ZFCModel.{u}} {G P : GroupCode M} {A B r q T : M.obj}

theorem Tiles.size (h : Action G P A r) (s : Symmetric P) (v : Tiles G P A r T)
    (hc : M.AtMost A M.omega) : M.Equinum T M.K := by
  obtain ⟨D,hD⟩ := M.cartesian A T
  obtain ⟨p,hp⟩ := M.relate M.K D (M.env r)
    (fun t => ∃ x a g, t 1 = M.ordered x a ∧ M.atPair (t 2) x g ∧ M.atPair g a (t 0))
    (by sets16410)
  have le : M.AtMost M.K D := by
    apply disjoint_codes hp
    · intro z hz
      obtain ⟨x,a,hx,ha,rfl⟩ := v.cover _ hz
      exact ⟨_,(hD _).mpr ⟨_,_,hx,ha,rfl⟩,x,a,_,rfl,(h.graph.2 _ hx).2,
        (h.perm s hx).entry (v.inside _ ha)⟩
    · rintro z w y _ _ _ ⟨x,a,g,e,hg,p⟩ ⟨x',a',g',e',hg',p'⟩
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) (e.symm.trans e')
      have hx := (pair_domain h.graph hg).1
      have eq : M.app r x = g := map_at h.graph hg
      have eq' : M.app r x = g' := map_at h.graph hg'
      subst g g'
      exact (map_at (h.perm s hx).map p).symm.trans (map_at (h.perm s hx).map p')
  apply antisymm (M := M) (sub_bound (M := M) v.inside)
  by_contra hn
  obtain ⟨a,ca,ha,ht⟩ := below_cardinal (M := M) M.laws.K_spec.1.1 hn
  rcases ord_compare (M := M) M.omega_ord ca.1 with e|e
  · apply smaller (M := M) M.laws.K_spec.1.1 (omega_lt_K M)
    exact trans (M := M) le (prod_le (M := M) (omega_inf M) hD hc
      (trans (M := M) ht (sub_bound (M := M) e)))
  · apply smaller (M := M) M.laws.K_spec.1.1 ha
    exact trans (M := M) le (prod_le (M := M) ⟨ca,.inr e⟩ hD
      (trans (M := M) hc (sub_bound (M := M) (ca.1.1 _ e))) ht)

theorem Action.align (h : Action G P A r) (s : Symmetric P) (u : Action G P A q)
    (hc : M.AtMost A M.omega) :
    ∃ j, M.mem j P.carrier ∧ ∀ x z, M.mem x A → M.mem z M.K →
      M.app j (M.app (M.app r x) z) = M.app (M.app q x) (M.app j z) := by
  obtain ⟨S,vs⟩ := h.tiles s
  obtain ⟨T,vt⟩ := u.tiles s
  have a := Tiles.size h s vs hc
  have b := Tiles.size u s vt hc
  obtain ⟨f,hf,fi,fo⟩ := antisymm (M := M)
    (trans (M := M) (small_of_equinum (M := M) a) (sym_bound (M := M) b))
    (trans (M := M) (small_of_equinum (M := M) b) (sym_bound (M := M) a))
  obtain ⟨p,hp⟩ := M.relate M.K M.K (push f (push r (M.env q)))
    (fun t => ∃ i x y g k, M.atPair (t 2) x y ∧ M.atPair (t 3) i g ∧ M.atPair (t 4) i k ∧
      M.atPair g x (t 0) ∧ M.atPair k y (t 1)) (by sets16410)
  have fm {x} (hx : M.mem x S) := vt.inside _ (hf.2 _ hx).1
  obtain ⟨j,hj,e⟩ := select hp (by
    intro z hz
    obtain ⟨i,x,hi,hx,rfl⟩ := vs.cover _ hz
    exact ⟨_,(u.perm s hi).mem (fm hx),_,_,_,_,_,(hf.2 _ hx).2,(h.graph.2 _ hi).2,
      (u.graph.2 _ hi).2,(h.perm s hi).entry (vs.inside _ hx),(u.perm s hi).entry (fm hx)⟩)
  have act {i x} (hi : M.mem i A) (hx : M.mem x S) :
      M.app j (M.app (M.app r i) x) = M.app (M.app q i) (M.app f x) := by
    obtain ⟨n,y,z,g,k,fy,ng,nk,gy,kz⟩ := e _ ((h.perm s hi).mem (vs.inside _ hx))
    have hy := (pair_domain hf fy).1
    have hn := (pair_domain h.graph ng).1
    have eg : M.app r n = g := map_at h.graph ng
    have ek : M.app q n = k := map_at u.graph nk
    have ez : M.app f y = z := map_at hf fy
    subst g k z
    obtain ⟨rfl,rfl⟩ := vs.unique _ _ _ _ hn hi hy hx (map_at (h.perm s hn).map gy)
    exact (map_at (u.perm s hn).map kz).symm
  refine ⟨j,(s.perms _).mpr ⟨hj,?_,?_⟩,?_⟩
  · intro z w hz hw eq
    obtain ⟨i,x,hi,hx,rfl⟩ := vs.cover _ hz
    obtain ⟨l,y,hl,hy,rfl⟩ := vs.cover _ hw
    rw [act hi hx,act hl hy] at eq
    obtain ⟨rfl,t⟩ := vt.unique _ _ _ _ hi hl (hf.2 _ hx).1 (hf.2 _ hy).1 eq
    rw [fi _ _ hx hy t]
  · intro z hz
    obtain ⟨i,y,hi,hy,rfl⟩ := vt.cover _ hz
    obtain ⟨x,hx,rfl⟩ := fo _ hy
    exact ⟨_,(h.perm s hi).mem (vs.inside _ hx),act hi hx⟩
  · intro y z hy hz
    obtain ⟨i,x,hi,hx,rfl⟩ := vs.cover _ hz
    rw [← h.eval s hy hi (vs.inside _ hx),act (h.sub.2.2.2 _ _ hy hi) hx,
      u.eval s hy hi (fm hx),act hi hx]

theorem Action.restrict (h : Action G P B q) (ha : G.subgroup A) (le : M.sub A B) :
    ∃ r, Action G P A r ∧ ∀ x, M.mem x A → M.app r x = M.app q x := by
  obtain ⟨t,ht⟩ := M.relate A P.carrier (M.env q)
    (fun s => M.atPair (s 2) (s 0) (s 1)) (by sets16410)
  obtain ⟨r,hr,e⟩ := select ht fun _ hx => ⟨_,h.graph.2 _ (le _ hx)⟩
  have eq (x) (hx : M.mem x A) : M.app r x = M.app q x := (map_at h.graph (e _ hx)).symm
  refine ⟨r,⟨ha,hr,(eq _ ha.2.1).trans h.unit,?_,?_⟩,eq⟩
  · intro x y hx hy
    rw [eq _ hx,eq _ hy,eq _ (ha.2.2.2 _ _ hx hy),h.mul _ _ (le _ hx) (le _ hy)]
  · intro x y z hx hy hz he
    rw [eq _ hx,eq _ hy] at he
    exact h.free _ _ _ (le _ hx) (le _ hy) hz he

end IU16410.Spectrum
