import IU13B1Inaccessible
import IU13B1Lift

namespace IU13B1.Large
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
universe u
variable {M : ZFCModel.{u}} {k U d A B I R : M.obj}

/-- The image of any internally small domain is bounded at a regular
cardinal, by pulling it back along an internal injection. -/
theorem small_bound (h : Inaccessible M k) (s : Small M k I)
    {f : M.obj} (m : M.Map f I k) :
    ∃ b, M.mem b k ∧ ∀ i, M.mem i I → M.mem (M.app f i) b := by
  obtain ⟨d,hd,g,r,inj⟩ := s
  obtain ⟨R,t⟩ := M.relate d k (push g (M.env f))
    (fun u => ∀ i, M.atPair (u 2) i (u 0) → M.atPair (u 3) i (u 1)) (by int16410)
  change M.Rel d k R (fun a y => ∀ i, M.atPair g i a → M.atPair f i y) at t
  obtain ⟨w,hw,p⟩ := select t (fun a _ => by
    rcases Classical.em (∃ i, M.atPair g i a) with ⟨i,u⟩|v
    · have l := (pair_domain r u).1
      refine ⟨_,(m.2 _ l).1,?_⟩
      intro j q
      have e := inj j i (pair_domain r q).1 l ((map_at r q).trans (map_at r u).symm)
      rw [e]
      exact (m.2 i l).2
    · exact ⟨M.omega,h.2.1,fun i u => (v ⟨i,u⟩).elim⟩)
  apply Classical.byContradiction
  intro no
  refine h.2.2.1.2.2 d hd ⟨w,hw,?_⟩
  intro b hb
  apply Classical.byContradiction
  intro none
  refine no ⟨b,hb,?_⟩
  intro i hi
  have q := r.2 i hi
  rw [map_at m (p _ q.1 _ q.2)]
  rcases h.1.1.2.2 _ _ hb (hw.2 _ q.1).1 with e|e|e
  · exact (none ⟨_,q.1,.inl e⟩).elim
  · exact (none ⟨_,q.1,.inr e⟩).elim
  · exact e

theorem regular_from_bounds (o : M.Ordinal k)
    (bound : ∀ d, M.mem d k → ∀ f, M.Map f d k →
      ∃ b, M.mem b k ∧ ∀ i, M.mem i d → M.mem (M.app f i) b) :
    M.Card k ∧ M.Cofinality k k := by
  have c : M.Card k := by
    refine ⟨o,?_⟩
    rintro d hd ⟨f,m,_,onto⟩
    obtain ⟨b,hb,t⟩ := bound _ hd _ m
    obtain ⟨i,hi,q⟩ := onto _ hb
    have x := t _ hi
    rw [q] at x
    exact not_self _ _ x
  obtain ⟨R,r⟩ := M.relate k k (M.env k) (fun s => s 0 = s 1) (by int16410)
  obtain ⟨w,m,t⟩ := select r (fun a ha => ⟨a,ha,rfl⟩)
  refine ⟨c,c,⟨w,m,fun a ha => ⟨a,ha,.inl (t a ha)⟩⟩,?_⟩
  rintro d hd ⟨f,j,cof⟩
  obtain ⟨b,hb,l⟩ := bound _ hd _ j
  obtain ⟨i,hi,u⟩ := cof _ hb
  exact not_self _ b (u.elim (fun e => e.symm ▸ l _ hi)
    fun e => o.2.1 _ hb _ (l _ hi) _ e)

end IU13B1.Large
