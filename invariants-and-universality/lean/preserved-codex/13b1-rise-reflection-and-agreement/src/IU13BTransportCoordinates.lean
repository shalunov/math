import IU13BTransportRanks

namespace IU13B1.Transport
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large IU13B1.Ground
open IU13B.ModelBT.Wadge.Projective
variable {M E : ZFCModel.{0}} (e : Inclusion M E) (onto : Function.Surjective e.j)
  {A B F G H T U V X Y f g j k n m x y z a b c d i l δ κ : M.obj}
set_option maxHeartbeats 2400000


open IU13B.ModelBT.Wadge.Rank IU13B2.Dyadic

/-- Split an arbitrary prescription into the two sequences on the very
same internal omega-one. The shared iteration reads such sequences. -/
theorem split (h : Prescriptions M A) :
    ∃ x y, M.Map x M.omegaOne (C M) ∧ M.Map y M.omegaOne (C M) ∧
      ∀ i, M.mem i M.omegaOne → M.app A i = M.ordered (M.app x i) (M.app y i) := by
  obtain ⟨B,p,m⟩ := h.map
  have values (i) (l : M.mem i M.omegaOne) :
      ∃ x y, M.mem x (C M) ∧ M.mem y (C M) ∧ Entry M A i x y := by
    obtain ⟨x,y,u,v,e⟩ := (p _).mp (m.2 _ l).1
    exact ⟨x,y,u,v,by unfold Entry; rw [←e]; exact (m.2 _ l).2⟩
  obtain ⟨_,r⟩ := M.relate M.omegaOne (C M) (M.env A)
    (fun s => ∃ y, Entry M (s 2) (s 0) (s 1) y) (by apply D.some; apply entry_code)
  obtain ⟨_,s⟩ := M.relate M.omegaOne (C M) (M.env A)
    (fun s => ∃ x, Entry M (s 2) (s 0) x (s 1)) (by apply D.some; apply entry_code)
  obtain ⟨x,a,b⟩ := select r (fun i l => by
    obtain ⟨x,y,u,_,e⟩ := values i l
    exact ⟨x,u,y,e⟩)
  obtain ⟨y,d,f⟩ := select s (fun i l => by
    obtain ⟨x,y,_,u,e⟩ := values i l
    exact ⟨y,u,x,e⟩)
  refine ⟨x,y,a,d,?_⟩
  intro i l
  obtain ⟨z,hz⟩ := b _ l
  obtain ⟨w,hw⟩ := f _ l
  have e := map_at m hz
  have g := ordered_inj (M := M) (e.symm.trans (map_at m hw))
  exact e.trans (congrArg (M.ordered (M.app x i)) g.2)

theorem join (a : M.Map x M.omegaOne (C M)) (b : M.Map y M.omegaOne (C M)) :
    ∃ Q B, M.Map Q M.omegaOne B ∧
      ∀ i, M.mem i M.omegaOne → M.app Q i = M.ordered (M.app x i) (M.app y i) := by
  obtain ⟨B,k⟩ := M.cartesian (C M) (C M)
  obtain ⟨_,r⟩ := M.relate M.omegaOne B (push x (M.env y))
    (fun s => ∃ u v, M.atPair (s 2) (s 0) u ∧ M.atPair (s 3) (s 0) v ∧
      s 1 = M.ordered u v) (by int16410)
  obtain ⟨Q,m,d⟩ := select r (fun _ l =>
    ⟨_,(k _).mpr ⟨_,_,(a.2 _ l).1,(b.2 _ l).1,rfl⟩,_,_,(a.2 _ l).2,(b.2 _ l).2,rfl⟩)
  refine ⟨Q,B,m,?_⟩
  intro i hi
  obtain ⟨u',v',u,v,g⟩ := d i hi
  change M.atPair x i u' at u
  change M.atPair y i v' at v
  rw [map_at a u,map_at b v]
  exact g

theorem map_eq {B W : E.obj} (f g I : E.obj) (m : E.Map f I B) (n : E.Map g I W)
    (h : ∀ i, E.mem i I → E.app f i = E.app g i) : f = g := by
  apply E.laws.ext
  intro t
  constructor
  · intro u
    obtain ⟨i,l,rfl⟩ := m.1 _ u
    rw [h _ l]
    exact (n.2 _ l).2
  intro v
  obtain ⟨i,l,rfl⟩ := n.1 _ v
  rw [←h _ l]
  exact (m.2 _ l).2

theorem restore {R : E.obj} (card : e.j M.omegaOne = E.omegaOne)
    (h : Prescriptions E R) (a : M.Map x M.omegaOne (C M)) (b : M.Map y M.omegaOne (C M))
    (l : ∀ i, E.mem i E.omegaOne →
      E.app R i = E.ordered (E.app (e.j x) i) (E.app (e.j y) i)) : ∃ Q, e.j Q = R := by
  obtain ⟨Q,B,m,d⟩ := join a b
  obtain ⟨_,_,u⟩ := h.map
  rw [←card] at u l
  refine ⟨Q,map_eq _ _ _ (map_image e m) u ?_⟩
  intro i hi
  obtain ⟨i,v,rfl⟩ := (e.members _ _).mp hi
  rw [l _ ((e.mem _ _).mpr v),app_image e a v,app_image e b v,app_image e m v,d _ v,e.ordered]

end IU13B1.Transport
