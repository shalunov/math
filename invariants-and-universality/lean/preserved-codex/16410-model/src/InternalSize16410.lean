import OmegaCard16410

/-! Choose global basic neighborhoods refining a countable point basis.
The resulting sequence distinguishes the point by its intersection.
No metric on the external carrier is used. -/
set_option autoImplicit false
set_option warningAsError true
namespace IU16410
open ZFCModel
universe u
variable {M : ZFCModel.{u}} {G : GroupCode M} {t k F : M.obj}

private theorem point_sequence (h : MetrizableSIN G t)
    {b : M.obj} (base : ∀ U, M.mem U t → ∀ x, M.mem x G.carrier → M.mem x U →
      Refines M t b k x U) (x : M.obj) (hx : M.mem x G.carrier) :
    ∃ f, M.Map f M.omega k ∧
      ∀ z, M.mem z G.carrier → ((∀ n i, M.atPair f n i → M.atPair b z i) ↔ z = x) := by
  obtain ⟨R,hR⟩ := h.firstCountable x hx
  let good (n i : M.obj) := M.atPair b x i ∧
    ∀ V, M.mem V t → M.mem x V → (∀ y, M.mem y V ↔ M.atPair R y n) →
      ∀ y, M.atPair b y i → M.mem y V
  obtain ⟨r,hr⟩ := M.relate M.omega k (push b (push x (push t (M.env R))))
    (fun s => M.atPair (s 2) (s 3) (s 1) ∧
      ∀ V, M.mem V (s 4) → M.mem (s 3) V → (∀ y, M.mem y V ↔ M.atPair (s 5) y (s 0)) →
        ∀ y, M.atPair (s 2) y (s 1) → M.mem y V) (by sets16410)
  change M.Rel M.omega k r good at hr
  have total (n) (_hn : M.mem n M.omega) : ∃ i, M.mem i k ∧ good n i := by
    by_cases existsV : ∃ V, M.mem V t ∧ M.mem x V ∧ (∀ y, M.mem y V ↔ M.atPair R y n)
    · obtain ⟨V,hV,xV,sec⟩ := existsV
      obtain ⟨i,W,hi,_,xW,sub,idx⟩ := base V hV x hx xV
      refine ⟨i,hi,(idx _).mp xW,?_⟩
      intro U _ _ u y hy
      exact (u _).mpr ((sec _).mp (sub _ ((idx _).mpr hy)))
    · obtain ⟨i,W,hi,_,xW,_,idx⟩ := base _ h.univ _ hx hx
      exact ⟨i,hi,(idx _).mp xW,fun V hV xV sec => (existsV ⟨V,hV,xV,sec⟩).elim⟩
  obtain ⟨f,hf,prop⟩ := select hr total
  refine ⟨f,hf,?_⟩
  intro z hz
  constructor
  · intro hz'
    apply Classical.byContradiction
    intro e
    obtain ⟨U,V,hu,_,xu,zv,disj⟩ := h.hausdorff _ _ hx hz (Ne.symm e)
    obtain ⟨n,W,hn,hw,xw,sub,sec⟩ := hR U hu xu
    exact disj z (sub z ((prop n hn).2 W hw xw sec z (hz' n _ (hf.2 _ hn).2))) zv
  · rintro rfl n i hi
    rw [← map_at hf hi]
    exact (prop n (pair_domain hf hi).1).1

theorem metrizable_bound (h : MetrizableSIN G t) (w : WeightLE G t k)
    (hs : ∀ f, M.mem f F ↔ M.Map f M.omega k) : M.AtMost G.carrier F := by
  obtain ⟨b,hb⟩ := w
  obtain ⟨r,hr⟩ := M.relate G.carrier F (push G.carrier (M.env b))
    (fun s => ∀ z, M.mem z (s 2) →
      ((∀ n i, M.atPair (s 1) n i → M.atPair (s 3) z i) ↔ z = s 0)) (by sets16410)
  apply disjoint_codes hr
  · intro x hx
    obtain ⟨f,hf,e⟩ := point_sequence h hb x hx
    exact ⟨f,(hs _).mpr hf,e⟩
  · intro x z y hx _ _ u v
    exact (v x hx).mp ((u x hx).mpr rfl)

theorem metrizable_closed_size (h : MetrizableSIN G t) (w : WeightLE G t k)
    (hs : M.CountablePower k) : M.AtMost G.carrier k := by
  obtain ⟨F,hm,e⟩ := hs
  exact ZFCModel.trans (metrizable_bound h w hm) (small_of_equinum e)

end IU16410
