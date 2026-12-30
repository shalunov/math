import RelaySelectedChosenIssuerNative

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 18000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
open IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
namespace IU13B2.Dyadic.InternalTree.Loom.RankSets
variable {M : ZFCModel.{0}}

private def SelectedOverlapIn (M : ZFCModel.{0}) (X f g : M.obj) :=
  ∀ d, M.mem d X → ∀ u, M.mem u X → ∀ z, M.mem z X →
    graphIn M X f d u → graphIn M X g d z → u = z

private theorem selected_overlap_adm (M : ZFCModel.{0}) :
    Adm M (fun X q => SelectedOverlapIn M X (q 0) (q 1)) := by
  have du := graphIn_adm_wide M 16 0 3 4 (by decide) (by decide) (by decide)
  have dz := graphIn_adm_wide M 16 1 3 5 (by decide) (by decide) (by decide)
  refine ((du.imp (dz.imp (Emb.equal M 4 5))).all 5 |>.all 4 |>.all 3).congr ?_
  intro X q
  simp (disch := decide) only [SelectedOverlapIn,Function.update_self,Function.update_of_ne]

/-- Choose a single total representative on U before the seed is known.
The two image functions agree throughout the intersection of their domains. -/
theorem actual_selected_partial_family {δ W X Y j K A f D U b : M.obj}
    (h : Inaccessible M δ) (v : levels M δ W)
    (el : Elementary M X Y j) (tx : M.isTrans X) (ty : M.isTrans Y)
    (inc : M.sub (M.app W δ) X) (kx : M.mem K (M.app W δ))
    (ax : M.mem A (M.app W δ)) (ux : M.mem U (M.app W δ))
    (ba : M.mem b A) (ff : PartialFunctionOn M K A f D) :
    ∃ g, M.Map g U A ∧
      (∀ d, M.mem d U → M.mem d D → M.app g d = M.app f d) ∧
      (∀ d, M.mem d U → ¬M.mem d D → M.app g d = b) ∧
      ∀ s, M.mem s (M.app j D) → M.mem s (M.app j U) →
        M.app (M.app j g) s = M.app (M.app j f) s := by
  have fm := ff.2.map
  obtain ⟨R,rr⟩ := M.relate U A (push f (push D (M.env b)))
    (fun q => M.atPair (q 2) (q 0) (q 1) ∨ (¬M.mem (q 0) (q 3) ∧ q 1 = q 4))
    (by sets16410)
  change M.Rel U A R (fun d z => M.atPair f d z ∨ (¬M.mem d D ∧ z = b)) at rr
  obtain ⟨g,gm,val⟩ := select rr (by
    intro d _
    by_cases dd : M.mem d D
    · exact ⟨_,(fm.2 _ dd).1,.inl (fm.2 _ dd).2⟩
    · exact ⟨b,ba,.inr ⟨dd,rfl⟩⟩)
  have agree d (du : M.mem d U) (dd : M.mem d D) : M.app g d = M.app f d :=
    (val _ du).elim (fun e => (map_at fm e).symm) (fun e => (e.1 dd).elim)
  refine ⟨g,gm,agree,?_,?_⟩
  · intro d du nd
    exact (val _ du).elim (fun e => (nd (pair_domain fm e).1).elim) And.right
  have dx := rank_subset_mem v kx ff.1
  have fx := inc _ (rank_map_mem h v dx ax fm)
  have gx := inc _ (rank_map_mem h v ux ax gm)
  have src : SelectedOverlapIn M X f g := by
    intro d dd u uu z zz a e
    have fu := (graphIn_iff tx fx dd uu).mp a
    have gz := (graphIn_iff tx gx dd zz).mp e
    rw [← map_at fm fu,← map_at gm gz]
    exact (agree _ (pair_domain gm gz).1 (pair_domain fm fu).1).symm
  have dst : SelectedOverlapIn M Y (M.app j f) (M.app j g) :=
    (el.transfer3 (selected_overlap_adm M) fx gx gx).mp src
  have fm' := elementary_literal_map_image el tx ty (inc _ dx) (inc _ ax) fx fm
  have gm' := elementary_literal_map_image el tx ty (inc _ ux) (inc _ ax) gx gm
  intro s sd su
  have sy := ty _ (el.1.2 _ (inc _ dx)).1 _ sd
  have uy := ty _ (el.1.2 _ (inc _ ax)).1 _ (fm'.2 _ sd).1
  have zy := ty _ (el.1.2 _ (inc _ ax)).1 _ (gm'.2 _ su).1
  exact (dst _ sy _ uy _ zy
    ((graphIn_iff ty (el.1.2 _ fx).1 sy uy).mpr (fm'.2 _ sd).2)
    ((graphIn_iff ty (el.1.2 _ gx).1 sy zy).mpr (gm'.2 _ su).2)).symm

theorem actual_selected_partial {δ W X Y j K A f D U s b : M.obj}
    (h : Inaccessible M δ) (v : levels M δ W)
    (el : Elementary M X Y j) (tx : M.isTrans X) (ty : M.isTrans Y)
    (inc : M.sub (M.app W δ) X) (kx : M.mem K (M.app W δ))
    (ax : M.mem A (M.app W δ)) (ux : M.mem U (M.app W δ))
    (ba : M.mem b A) (ff : PartialFunctionOn M K A f D)
    (sd : M.mem s (M.app j D)) (su : M.mem s (M.app j U)) :
    ∃ g, M.Map g U A ∧ M.app (M.app j g) s = M.app (M.app j f) s := by
  obtain ⟨g,gm,_,_,read⟩ := actual_selected_partial_family h v el tx ty inc kx ax ux ba ff
  exact ⟨g,gm,read _ sd su⟩

end IU13B2.Dyadic.InternalTree.Loom.RankSets
