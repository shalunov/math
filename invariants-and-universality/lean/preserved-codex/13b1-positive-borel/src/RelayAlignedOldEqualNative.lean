import RelayAlignedFactorNative
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
open IU13B2.Dyadic.StemCode IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
namespace IU13B2.Dyadic.InternalTree.Loom.RankSets
variable {V M : ZFCModel.{0}}

/-- Class equality can be read using only subsets from the old model.
The equalizer is formed before the inclusion. -/
theorem actual_aligned_old_equal
    {δ W A D S L q F f g : V.obj} {X Y p z : M.obj}
    (e : Inclusion V M) (h : Inaccessible V δ) (v : levels V δ W)
    (el : Elementary M X Y p) (tx : M.isTrans X) (ty : M.isTrans Y)
    (inc : M.sub (e.j (V.app W δ)) X) (ax : V.mem A (V.app W δ))
    (dx : V.mem D (V.app W δ)) (row : ExactSeedQuotient V D F A S L q)
    (zd : M.mem z (M.app p (e.j D)))
    (sec : ∀ a, V.sub a D → (V.mem a F ↔ M.mem z (M.app p (e.j a))))
    (fs : V.mem f S) (gs : V.mem g S) :
    V.app q f = V.app q g ↔ M.app (M.app p (e.j f)) z = M.app (M.app p (e.j g)) z := by
  have low u (ur : V.mem u (V.app W δ)) := inc _ ((e.mem _ _).mpr ur)
  have fm := (row.stock _).mp fs
  have gm := (row.stock _).mp gs
  have fx := low _ (rank_map_mem h v dx ax fm)
  have gx := low _ (rank_map_mem h v dx ax gm)
  obtain ⟨B,test⟩ := actual_seed_atomic_test fm gm true
  have sub : V.sub B D := fun _ ub => ((test _).mp ub).1
  have bx := low _ (rank_subset_mem v dx sub)
  have adm : Adm M (fun Z t => ∀ x, M.mem x Z → (M.mem x (t 2) ↔
      ∃ y, M.mem y Z ∧ graphIn M Z (t 0) x y ∧ graphIn M Z (t 1) x y)) := by
    have gf := graphIn_adm M 0 3 4 (by decide) (by decide) (by decide)
    have gg := graphIn_adm M 1 3 4 (by decide) (by decide) (by decide)
    refine (((Emb.member M 3 2).iff ((gf.and gg).some 4)).all 3).congr ?_
    intro Z t
    simp (disch := decide) only [Function.update_self,Function.update_of_ne]
  have move := (el.transfer3 adm fx gx bx).mp (by
    intro x xx
    constructor
    · intro xb
      obtain ⟨u,ub,rfl⟩ := (e.members _ _).mp xb
      have du := sub _ ub
      have eq : V.app f u = V.app g u := ((test _).mp ub).2
      have yx := tx _ (low _ ax) _ ((e.mem _ _).mpr (fm.2 _ du).1)
      refine ⟨_,yx,(graphIn_iff tx fx xx yx).mpr ((e.graph _ _ _).mpr (fm.2 _ du).2),
        (graphIn_iff tx gx xx yx).mpr ((e.graph _ _ _).mpr ?_)⟩
      rw [eq]
      exact (gm.2 _ du).2
    · rintro ⟨y,yx,fy,gy⟩
      obtain ⟨u,b,rfl,rfl,ub⟩ := actual_inclusion_graph_entry e ((graphIn_iff tx fx xx yx).mp fy)
      have ug := (e.graph _ _ _).mp ((graphIn_iff tx gx xx yx).mp gy)
      exact (e.mem _ _).mpr ((test _).mpr ⟨(pair_domain fm ub).1,
        (map_at fm ub).trans (map_at gm ug).symm⟩))
  have fp := elementary_literal_map_image el tx ty (low _ dx) (low _ ax) fx (lift_map e fm)
  have gp := elementary_literal_map_image el tx ty (low _ dx) (low _ ax) gx (lift_map e gm)
  have zy := ty _ (el.1.2 _ (low _ dx)).1 _ zd
  refine (row.atomic _ _ true fs gs).trans ((seed_accepted_iff_of_test test).trans
    ((sec _ sub).trans ((move _ zy).trans ?_)))
  constructor
  · rintro ⟨y,yy,fy,gy⟩
    exact (map_at fp ((graphIn_iff ty (el.1.2 _ fx).1 zy yy).mp fy)).trans
      (map_at gp ((graphIn_iff ty (el.1.2 _ gx).1 zy yy).mp gy)).symm
  · intro eq
    have yy := ty _ (el.1.2 _ (low _ ax)).1 _ (fp.2 _ zd).1
    refine ⟨_,yy,(graphIn_iff ty (el.1.2 _ fx).1 zy yy).mpr (fp.2 _ zd).2,
      (graphIn_iff ty (el.1.2 _ gx).1 zy yy).mpr ?_⟩
    rw [eq]
    exact (gp.2 _ zd).2

end IU13B2.Dyadic.InternalTree.Loom.RankSets
