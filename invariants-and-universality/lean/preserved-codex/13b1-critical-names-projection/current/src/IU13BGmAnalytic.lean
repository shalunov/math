import IU13BGmWitness

/-! Both complementary sets are projections of internally closed
subsets of Cantor² × Baire after the two wins and nonreductions. -/
namespace IU13B.ModelBT.Wadge
open IU16410 IU16410.ZFCModel
universe u
variable {M : ZFCModel.{u}}
variable {S H U V i n m x e u v x' e' u' v' : M.obj}
variable {F d W P t A D' b b' Y f j : M.obj}

theorem pull_witness (p : ∀ U, M.mem U t ↔ CantorOpen M U) (y : Baire M Y)
    (w : words M F) (k : M.Map d F M.omega) (h : outOfSquare M P t f) :
    ∃ R, M.Rel P Y R (fun z b => witness M d (M.app f z) b) ∧ closed_graph M P t Y R := by
  obtain ⟨R,q⟩ := M.relate P Y
    (push f (push d (push M.omega (push M.empty (M.env M.one)))))
    (fun s => ∃ x i j, M.atPair (s 2) (s 0) x ∧ M.atPair (s 1) (s 5) i ∧
      M.atPair (s 1) (s 6) j ∧ (violation M (s 3) x i j ∨ followsTree M (s 4) (s 3) x (s 1)))
    (by unfold violation followsTree; sets16410)
  have r : M.Rel P Y R (fun z b => witness M d (M.app f z) b) := by
    refine ⟨q.1,?_⟩
    intro z b hz hb
    have m := (y _).mp hb
    rw [q.2 _ _ hz hb]
    constructor
    · rintro ⟨x,i,j,u,v,a,g⟩
      change M.atPair f z x at u
      change M.atPair b M.empty i at v
      change M.atPair b M.one j at a
      unfold witness
      rw [map_at h.1 u,map_at m v,map_at m a]
      exact g
    · intro j
      have e := M.laws.infinity.1.1
      exact ⟨_,_,_,(h.1.2 _ hz).2,(m.2 _ e).2,(m.2 _ (M.laws.infinity.1.2 _ e)).2,j⟩
  refine ⟨R,r,?_⟩
  intro z b hz hb l
  obtain ⟨n,i,hn,hi,loc⟩ := witness_closed w k ((y _).mp hb) (fun j => l ((r.2 _ _ hz hb).mpr j))
  obtain ⟨C,c,s⟩ := cylinder p hi (M.app f z)
  obtain ⟨U,u,g⟩ := h.2 _ c
  refine ⟨U,n,u,(g _).mpr ⟨hz,(s _).mpr ⟨(h.1.2 _ hz).1,.self _ _ _⟩⟩,hn,?_⟩
  intro z' b' hz' hb' a j
  obtain ⟨m,v⟩ := (g _).mp hz'
  exact loc _ _ ((s _).mp v).2 ((y _).mp hb') a ((r.2 _ _ m hb').mp j)

def analytic (M : ZFCModel.{u}) (P t Y A : M.obj) :=
  ∃ R, closed_graph M P t Y R ∧
    (∀ j, M.mem j R → ∃ z b, M.mem z P ∧ M.mem b Y ∧ j = M.ordered z b) ∧
    ∀ z, M.mem z A ↔ M.mem z P ∧ ∃ b, M.mem b Y ∧ M.atPair R z b

theorem analytic_preimage (p : ∀ U, M.mem U t ↔ CantorOpen M U) (y : Baire M Y)
    (w : words M F) (k : M.Map d F M.omega) (s : WF M F d W) (h : outOfSquare M P t f)
    (l : M.sub A P) (c : ∀ z, M.mem z P → (M.mem z A ↔ ¬M.mem (M.app f z) W)) :
    analytic M P t Y A := by
  obtain ⟨R,r,u⟩ := pull_witness p y w k h
  refine ⟨R,u,r.1,?_⟩
  intro z
  constructor
  · intro a
    have hz := l _ a
    obtain ⟨b,q,b'⟩ := (witness_iff k s (h.1.2 _ hz).1).mp ((c _ hz).mp a)
    have hb := (y _).mpr q
    exact ⟨hz,b,hb,(r.2 _ _ hz hb).mpr b'⟩
  · rintro ⟨hz,b,hb,j⟩
    exact (c _ hz).mpr ((witness_iff k s (h.1.2 _ hz).1).mpr
      ⟨b,(y _).mp hb,(r.2 _ _ hz hb).mp j⟩)

theorem two_projections (z : M.Product (M.power M.omega) (M.power M.omega) P)
    (p : ∀ W, M.mem W t ↔ CantorOpen M W) (y : Baire M Y)
    (w : words M F) (k : M.Map d F M.omega) (s : WF M F d W)
    (a : M.sub A P) (c : complement M P A D')
    (g : determined M W A) (g' : determined M W D')
    (l : ¬toSquare M P t W A) (l' : ¬toSquare M P t W D') :
    analytic M P t Y A ∧ analytic M P t Y D' := by
  obtain ⟨f,h,r,q,v⟩ := two_games z p c g g' l l'
  constructor
  · apply analytic_preimage p y w k s q a
    intro j hj
    obtain ⟨x,b,hx,hb,rfl⟩ := (z _).mp hj
    have t := (v x b hx hb).2
    exact ⟨fun e u => t.mp u e,fun e => Classical.byContradiction (fun u => e (t.mpr u))⟩
  · apply analytic_preimage p y w k s r (fun _ d => ((c _).mp d).1)
    intro j hj
    obtain ⟨x,b,hx,hb,rfl⟩ := (z _).mp hj
    have t := (v x b hx hb).1
    exact ⟨fun e u => ((c _).mp e).2 (t.mp u),fun e => (c _).mpr ⟨hj,fun u => e (t.mpr u)⟩⟩

end IU13B.ModelBT.Wadge
