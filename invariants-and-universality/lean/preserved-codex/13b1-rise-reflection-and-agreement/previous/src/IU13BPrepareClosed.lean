import IU13BPrepareRecursion

namespace IU13B1.Prepare
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU11121.Forcing IU11121.Extension
open IU13B.ModelBT.Line.Lz IU13B1.Large
variable {M : ZFCModel.{0}} {P : IU11121.Forcing.Order M.toSets}
  (L : Presentation P) {G : Set M.obj} (g : Generic P G)
  {A D X T C R S Q U Y H V F B I W K Z i j n f d p q x y a b : M.obj}
set_option maxHeartbeats 1300000

def ClosedOrder (L : Presentation P) :=
  ∀ F, M.Map F M.omega L.carrier →
    (∀ i, M.mem i M.omega → Refines P (M.app F (M.succ i)) (M.app F i)) →
      ∃ q, P.valid q ∧ ∀ i, M.mem i M.omega → Refines P q (M.app F i)

theorem nested (m : M.Map F M.omega C)
    (step : ∀ i, M.mem i M.omega → M.sub (M.app F i) (M.app F (M.succ i))) :
    ∀ j, M.mem j M.omega → ∀ i, M.mem i j → M.sub (M.app F i) (M.app F j) := by
  have h : ∀ j, M.mem j M.omega → ∀ i p q, M.mem i j → M.atPair F i p →
      M.atPair F j q → M.sub p q := by
    refine M.induct (M.env F)
      (fun s => ∀ i p q, M.mem i (s 0) → M.atPair (s 1) i p →
        M.atPair (s 1) (s 0) q → M.sub p q) (by int16410) ?_ ?_
    · exact fun _ _ _ t => (M.laws.empty_spec _ t).elim
    intro j hj ih i p q t u v
    change M.mem i (M.succ j) at t
    change M.atPair F i p at u
    change M.atPair F (M.succ j) q at v
    rw [←map_at m v]
    rcases (M.mem_succ _ _).mp t with t|rfl
    · exact fun x a => step _ hj x (ih i p _ t u (m.2 _ hj).2 x a)
    rw [←map_at m u]
    exact step _ hj
  exact fun j hj i t => h j hj i _ _ t (m.2 _ (M.omega_ord.1 _ hj _ t)).2 (m.2 _ hj).2

theorem collapse_closed (A : Presentation (order M I)) : ClosedOrder A := by
  intro F m step
  have valid (i) (hi : M.mem i M.omega) : Cond M M.omega I (M.app F i) :=
    (A.valid _).mp (m.2 _ hi).1
  have mono := nested m (fun _ h => (step _ h).2.2)
  obtain ⟨R,r⟩ := M.relate M.omega I (M.env F)
    (fun s => ∃ p, M.atPair (s 2) (s 0) p ∧ M.mem (s 1) p) (by int16410)
  change M.Rel M.omega I R (fun i t => ∃ p, M.atPair F i p ∧ M.mem t p) at r
  obtain ⟨q,l,u⟩ := small_union r (M.refl_bound _) (by
    intro i hi D d
    apply ZFCModel.trans _ (valid _ hi).2.1
    apply sub_bound
    intro x hx
    obtain ⟨_,p,v,g⟩ := (d _).mp hx
    rwa [map_at m v])
  have cover (i) (hi : M.mem i M.omega) : M.sub (M.app F i) q :=
    fun _ h => (u _).mpr ⟨(valid _ hi).1 _ h,i,hi,_,(m.2 _ hi).2,h⟩
  have ok : Cond M M.omega I q := by
    refine ⟨fun _ w => ((u _).mp w).1,l,?_⟩
    intro z x y a b
    obtain ⟨_,i,hi,_,v,g⟩ := (u _).mp a
    obtain ⟨_,j,hj,_,w,t⟩ := (u _).mp b
    rw [←map_at m v] at g
    rw [←map_at m w] at t
    rcases M.omega_ord.2.2 _ _ hi hj with rfl|h|h
    · exact (valid _ hi).2.2 z x y g t
    · exact (valid _ hj).2.2 z x y (mono j hj i h _ g) t
    exact (valid _ hi).2.2 z x y g (mono i hi j h _ t)
  exact ⟨q,ok,fun i hi => ⟨ok,valid _ hi,cover i hi⟩⟩

def CoversRows (M : ZFCModel.{0}) (o E D p : M.obj) :=
  ∀ i, M.mem i o → ∃ q, M.atPair E p q ∧ M.atPair D i q

include g in
theorem fusion (closed : ClosedOrder L) (d : DenseRows L D) :
    ∃ p ∈ G, CoversRows M M.omega L.edges D p := by
  obtain ⟨B,h⟩ := M.cut L.carrier (push M.omega (push L.edges (M.env D)))
    (fun s => CoversRows M (s 1) (s 2) (s 3) (s 0)) (by unfold CoversRows; int16410)
  change ∀ p, M.mem p B ↔ M.mem p L.carrier ∧ CoversRows M M.omega L.edges D p at h
  obtain ⟨p,v,u⟩ := g.meets (d := B) (by
    intro p hp
    obtain ⟨F,m,a,s⟩ := chain L d hp
    obtain ⟨q,j,l⟩ := closed _ m (fun i hi => (s i hi).1)
    refine ⟨q,(h _).mpr ⟨(L.valid _).mpr j,?_⟩,by rw [←a]; exact l _ M.laws.infinity.1.1⟩
    exact fun i hi => ⟨_,(L.edge _ _).mpr (l _ (M.laws.infinity.1.2 _ hi)),(s _ hi).2⟩)
  exact ⟨p,v,((h _).mp u).2⟩

end IU13B1.Prepare
