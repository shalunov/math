import IU13BAgBoth

/-! Enumerate distinct, free prescriptions by an actual map on the
model's omega-one. Countably many eventual tapes are discarded first. -/
namespace IU13B.ModelBT.Wadge.Rank
open IU16410 IU16410.ZFCModel Line.Dyad Line.Lz
universe u
variable {M : ZFCModel.{u}} {D f : M.obj}

theorem free_inputs (size : M.Equinum D M.omegaOne)
    (sub : M.sub D (M.power M.omega)) :
    ∃ r, M.Map r M.omegaOne D ∧ M.InjOn r M.omegaOne ∧
      ∀ i, M.mem i M.omegaOne → ¬ Eventually M M.omega (M.app r i) := by
  obtain ⟨E,small,t⟩ := eventual_set M
  obtain ⟨A,a⟩ := M.cut D (M.env E) (fun s => ¬ M.mem (s 0) (s 1)) (by int16410)
  change ∀ x, M.mem x A ↔ M.mem x D ∧ ¬ M.mem x E at a
  have big : M.AtMost M.omegaOne A := by
    apply Classical.byContradiction
    intro no
    obtain ⟨_,_,u,h⟩ := below_cardinal (first M).1 no
    obtain ⟨B,b,q⟩ := join_small (ZFCModel.trans h (below_one u)) small
    apply uncountable M
    refine ZFCModel.trans (sym_bound size) (ZFCModel.trans (sub_bound ?_) b)
    intro x xd
    exact (q _).mpr ((Classical.em (M.mem x E)).elim Or.inr (fun n => Or.inl ((a _).mpr ⟨xd,n⟩)))
  obtain ⟨r,m,j⟩ := big
  have k (i) (hi : M.mem i M.omegaOne) := (a _).mp (m.2 _ hi).1
  exact ⟨r,⟨m.1,fun _ hi => ⟨(k _ hi).1,(m.2 _ hi).2⟩⟩,j,
    fun _ hi e => (k _ hi).2 ((t _).mpr ⟨sub _ (k _ hi).1,e⟩)⟩

def Entry (M : ZFCModel.{u}) (P i x y : M.obj) :=
  M.atPair P i (M.ordered x y)

theorem entry_code (M : ZFCModel.{u}) (p i x y : Nat) :
    M.D (fun s => Entry M (s p) (s i) (s x) (s y)) := by
  have d : M.D (fun s => ∃ w, M.atPair (s p) (s i) w ∧ w = M.ordered (s x) (s y)) := by
    int16410
  apply d.congr
  intro s
  exact ⟨fun ⟨_,h,e⟩ => by rw [e] at h; exact h,fun h => ⟨_,h,rfl⟩⟩

structure Prescriptions (M : ZFCModel.{u}) (P : M.obj) : Prop where
  map : ∃ B, M.Product (M.power M.omega) (M.power M.omega) B ∧ M.Map P M.omegaOne B
  free : ∀ i x y, Entry M P i x y → ¬Eventually M M.omega x
  distinct : ∀ i j x y z, Entry M P i x y → Entry M P j x z → i = j

theorem enumerate (size : M.Equinum D M.omegaOne) (sub : M.sub D (M.power M.omega))
    (h : M.Map f D (M.power M.omega)) :
    ∃ P, Prescriptions M P ∧ ∀ i x y, Entry M P i x y → M.mem x D ∧ M.app f x = y := by
  obtain ⟨r,m,j,k⟩ := free_inputs size sub
  obtain ⟨B,b⟩ := M.cartesian (M.power M.omega) (M.power M.omega)
  obtain ⟨R,t⟩ := M.relate M.omegaOne B (push r (M.env f))
    (fun s => ∃ x y, M.atPair (s 2) (s 0) x ∧ M.atPair (s 3) x y ∧
      s 1 = M.ordered x y) (by int16410)
  change M.Rel M.omegaOne B R (fun i v => ∃ x y, M.atPair r i x ∧ M.atPair f x y ∧
    v = M.ordered x y) at t
  obtain ⟨P,p,w⟩ := select t (fun i hi => by
    obtain ⟨x,a⟩ := m.2 _ hi
    obtain ⟨y,c⟩ := h.2 _ x
    exact ⟨_,(b _).mpr ⟨_,_,sub _ x,y,rfl⟩,_,_,a,c,rfl⟩)
  have values {i x y} (z : Entry M P i x y) : M.mem i M.omegaOne ∧
      M.app r i = x ∧ M.mem x D ∧ M.app f x = y := by
    have hi := (pair_domain p z).1
    obtain ⟨u,v,a,c,e⟩ := w i hi
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) ((map_at p z).symm.trans e)
    exact ⟨hi,map_at m a,(pair_domain h c).1,map_at h c⟩
  refine ⟨P,⟨⟨_,b,p⟩,?_,?_⟩,fun _ _ _ z => (values z).2.2⟩
  · intro i x y z
    rw [← (values z).2.1]
    exact k i (values z).1
  · intro i l x y z a c
    exact j i l (values a).1 (values c).1 ((values a).2.1.trans (values c).2.1.symm)

end IU13B.ModelBT.Wadge.Rank
