import IU13B1Stations

/-! Internal pressing down followed by small-fiber thinning. -/
namespace IU13B1.Reflection
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
universe u
variable {M : ZFCModel.{u}} {a i x y b S f F : M.obj}
variable {I Z T : M.obj}

theorem constant_often (h : Stationary M T) (sm : M.AtMost I M.omegaOne)
    (m : M.Map f S Z) (sub : M.sub T S) (p : ∀ a, M.mem a T → M.mem (M.app f a) I) :
    ∃ z X, M.mem z I ∧ M.sub X T ∧ unbounded M X ∧ ∀ a, M.mem a X → M.app f a = z := by
  apply Classical.byContradiction
  intro no
  obtain ⟨R,r⟩ := M.relate I M.omegaTwo (push T (M.env f))
    (fun s => ∀ a, M.mem a (s 2) → M.atPair (s 3) a (s 0) → ¬M.mem (s 1) a)
    (by int16410)
  change M.Rel I M.omegaTwo R (fun z b => ∀ a, M.mem a T → M.atPair f a z →
      ¬M.mem b a) at r
  obtain ⟨g,hg,u⟩ := select r (fun z hz => by
    obtain ⟨X,t⟩ := M.cut T (push f (M.env z))
      (fun s => M.atPair (s 1) (s 0) (s 2)) (by int16410)
    change ∀ a, M.mem a X ↔ M.mem a T ∧ M.atPair f a z at t
    apply Classical.byContradiction
    intro stop
    refine no ⟨z,X,hz,fun _ k => ((t _).mp k).1,?_,fun _ k => map_at m ((t _).mp k).2⟩
    intro x hx
    apply Classical.byContradiction
    intro bounded
    exact stop ⟨x,hx,fun a ha k e => bounded ⟨a,(t a).mpr ⟨ha,k⟩,e⟩⟩)
  obtain ⟨β,β₂,bnd⟩ := bounded_map sm hg
  obtain ⟨a,ha,t⟩ := h.large β β₂
  exact u _ (p a ha) _ ha (m.2 a (sub _ ha)).2
    (M.laws.omegaTwo_spec.1.1.2.1 _ (h.1 _ ha) _ t _ (bnd _ (p a ha)))

/-- A record can include both formula numbers and their common parameter.
F i is the internal set of records from stage i. -/
theorem freeze (h : Stationary M S) (m : M.Map f S Z)
    (family : M.Map F M.omegaTwo (M.power Z))
    (small : ∀ i, M.mem i M.omegaTwo → M.AtMost (M.app F i) M.omegaOne)
    (early : ∀ a, M.mem a S → ∃ i, M.mem i a ∧ M.mem (M.app f a) (M.app F i)) :
    ∃ i T z X, M.mem i M.omegaTwo ∧ Stationary M T ∧ M.sub T S ∧
      (∀ a, M.mem a T → M.mem i a ∧ M.mem (M.app f a) (M.app F i)) ∧
      M.mem z (M.app F i) ∧ M.sub X T ∧ unbounded M X ∧
      ∀ a, M.mem a X → M.app f a = z := by
  obtain ⟨R,r⟩ := M.relate S M.omegaTwo (push f (M.env F))
    (fun s => M.mem (s 1) (s 0) ∧ ∃ z U, M.atPair (s 2) (s 0) z ∧
      M.atPair (s 3) (s 1) U ∧ M.mem z U) (by int16410)
  change M.Rel S M.omegaTwo R (fun a i => M.mem i a ∧
    ∃ z U, M.atPair f a z ∧ M.atPair F i U ∧ M.mem z U) at r
  obtain ⟨g,hg,t⟩ := select r (fun a ha => by
    obtain ⟨j,hj,q⟩ := early a ha
    have j₂ := M.laws.omegaTwo_spec.1.1.1 _ (h.1 _ ha) _ hj
    exact ⟨j,j₂,hj,_,_,(m.2 _ ha).2,(family.2 _ j₂).2,q⟩)
  obtain ⟨i,T,hi,c,e⟩ := press_down h hg (fun _ ha => (t _ ha).1)
  have sub : M.sub T S := fun _ ha => ((e _).mp ha).1
  have w (a) (ha : M.mem a T) : M.mem i a ∧ M.mem (M.app f a) (M.app F i) := by
    rw [← ((e a).mp ha).2]
    obtain ⟨p,z,U,v,s,k⟩ := t a (sub _ ha)
    rw [map_at m v,map_at family s]
    exact ⟨p,k⟩
  obtain ⟨z,X,q⟩ := constant_often c (small i hi) m sub (fun _ ha => (w _ ha).2)
  exact ⟨i,T,z,X,hi,c,sub,w,q⟩

end IU13B1.Reflection
