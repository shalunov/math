import CopyActions16412

/-! Separate the countable free action graphs inside the model by a
membership formula. This permits one choice of extensions for all histories. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
universe u
namespace IU16410.Spectrum
open ZFCModel
variable {M : ZFCModel.{u}} {G P : GroupCode M} {U r X A : M.obj}

def Admissible (G P : GroupCode M) (U r : M.obj) :=
  ∃ A, Action G P A r ∧ M.AtMost A M.omega ∧ Values M r U

def ActionFormula (N : ZFCModel.{u}) (a m e inv n d U ω r : N.obj) :=
  ∃ A, N.sub A a ∧ N.mem e A ∧ N.AtMost A ω ∧ N.Map r A U ∧ N.atPair r e d ∧
    (∀ x y, N.mem x A → N.atPair inv x y → N.mem y A) ∧
    (∀ x y z b c, N.atPair r x b → N.atPair r y c → MulAt N m x y z →
      ∃ w, N.atPair r z w ∧ MulAt N n b c w) ∧
    ∀ x y b c z w, N.atPair r x b → N.atPair r y c →
      N.atPair b z w → N.atPair c z w → x = y

theorem action_iff (s : Symmetric P) (hu : M.sub U P.carrier) :
    Admissible G P U r ↔ ActionFormula M G.carrier G.mul G.id G.inv P.mul P.id U M.omega r := by
  constructor
  · rintro ⟨A,h,hc,vals⟩
    refine ⟨A,h.sub.1,h.sub.2.1,hc,⟨h.graph.1,fun _ hx => ⟨vals _ _ (h.graph.2 _ hx).2,
      (h.graph.2 _ hx).2⟩⟩,?_,?_,?_,?_⟩
    · rw [← h.unit]
      exact (h.graph.2 _ h.sub.2.1).2
    · intro x y hx hy
      rw [← map_at G.unary hy]
      exact h.sub.2.2.1 _ hx
    · intro x y z b c hb hc' hz
      have hx := (pair_domain h.graph hb).1
      have hy := (pair_domain h.graph hc').1
      rw [← prod_unique G hz,← map_at h.graph hb,← map_at h.graph hc']
      refine ⟨_,(h.graph.2 _ (h.sub.2.2.2 _ _ hx hy)).2,?_⟩
      rw [h.mul _ _ hx hy]
      exact prod_graph P (h.graph.2 _ hx).1 (h.graph.2 _ hy).1
    · intro x y b c z w hb hc' hz hw
      have hx := (pair_domain h.graph hb).1
      have hy := (pair_domain h.graph hc').1
      rw [← map_at h.graph hb] at hz
      rw [← map_at h.graph hc'] at hw
      exact h.free _ _ _ hx hy (pair_domain (h.perm s hx).map hz).1
        ((map_at (h.perm s hx).map hz).trans (map_at (h.perm s hy).map hw).symm)
  · rintro ⟨A,le,id,cc,h,he,iv,mul,free⟩
    have g : M.Map r A P.carrier := ⟨h.1,fun _ hx => ⟨hu _ (h.2 _ hx).1,(h.2 _ hx).2⟩⟩
    have mult (x y) (hx : M.mem x A) (hy : M.mem y A) :=
      mul _ _ _ _ _ (h.2 _ hx).2 (h.2 _ hy).2 (prod_graph G (le _ hx) (le _ hy))
    refine ⟨A,⟨⟨le,id,fun _ hx => iv _ _ hx (G.unary.2 _ (le _ hx)).2,?_⟩,g,
      map_at g he,?_,?_⟩,cc,fun _ _ e => (pair_domain h e).2⟩
    · intro x y hx hy
      obtain ⟨_,e,_⟩ := mult _ _ hx hy
      exact (pair_domain g e).1
    · intro x y hx hy
      obtain ⟨_,e,p⟩ := mult _ _ hx hy
      exact (map_at g e).trans (prod_unique P p).symm
    · intro x y z hx hy hz eq
      apply free _ _ _ _ _ _ (h.2 _ hx).2 (h.2 _ hy).2 (((s.perms _).mp (g.2 _ hx).1).entry hz)
      rw [eq]
      exact ((s.perms _).mp (g.2 _ hy).1).entry hz

theorem action_set (s : Symmetric P) (hu : M.sub U P.carrier)
    (hp : M.Product G.carrier P.carrier X) :
    ∃ S, ∀ r, M.mem r S ↔ Admissible G P U r := by
  obtain ⟨S,hS⟩ := M.cut (M.power X)
    (push G.carrier (push G.mul (push G.id (push G.inv (push P.mul
      (push P.id (push U (M.env M.omega))))))))
    (fun t => ActionFormula M (t 1) (t 2) (t 3) (t 4) (t 5) (t 6) (t 7) (t 8) (t 0))
    (by unfold ActionFormula MulAt; sets16410)
  refine ⟨S,fun r => ⟨fun hr => (action_iff s hu).mpr ((hS _).mp hr).2,
    fun h => (hS _).mpr ⟨(M.laws.power_spec _ _).mpr ?_,(action_iff s hu).mp h⟩⟩⟩
  obtain ⟨A,a,_,_⟩ := h
  intro p e
  obtain ⟨x,hx,rfl⟩ := a.graph.1 _ e
  exact (hp _).mpr ⟨_,_,a.sub.1 _ hx,(a.graph.2 _ hx).1,rfl⟩

end IU16410.Spectrum
