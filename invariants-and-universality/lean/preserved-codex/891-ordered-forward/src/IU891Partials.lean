import IU891Independent

/-! Reading the portions of one target random block assigned to each
source block. Indices in a finite list have the same interpretation
as in a countable list. -/
open IU16410 IU823FO IU881 Classical
open IU882 (Ultra Big big_congr)
open IU881.Freeze
noncomputable section
namespace IU891.Ordered
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ} {n i j k l : N M}
variable {p q x y B C E I a b R s t : M.obj} {W T : Word M} {w : Table M}
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 6000

def useHere (T : Word M) (R : M.obj) (j k t : N M) :=
  M.mem t.v (T.rows j) ∧ whichBlock R j t.v = k
def rowSource (R : M.obj) (j t : N M) := asN M (whichRow R j t.v)

theorem useD (T : Word M) (R : M.obj) (j k : N M) : RowSet (useHere T R j k) := by
  intro Δ G v h
  exact (h.v.mem (V.const _)).and ((Num.norm (IU881.firstV ((V.const R).rd
    ((V.const j.v).ord h.v)))).eq (Num.const _))

theorem rowSource_in (R : M.obj) (j : N M) : Inside (rowSource R j) :=
  graph_exists (Num.norm (secondV ((V.const R).rd
    ((V.const j.v).ord (Num.norm (V.root M)).v))))

theorem use_inj (m : Matching W T R C) (h : M.mem j.v T.tags) (k : N M) :
    OnRows (useHere T R j k) (rowSource R j) := by
  intro u v a b e
  have hu : T.site j u.v := ⟨T.tagged _ h,h,a.1⟩
  have hv : T.site j v.v := ⟨T.tagged _ h,h,b.1⟩
  have l := m.random j u.v hu
  have r := m.random j v.v hv
  have eq := row_index (site_nat l.2.2.1) (site_nat r.2.2.1) e
  apply N.ext
  apply (m.distinct _ _ _ _ hu hv _).2
  rw [l.1,r.1,a.2,b.2,eq]

def stageRow (T : Word M) (R : M.obj) (j k : N M) (p : M.obj) (z : Real M) (t : M.obj) :=
  if whichBlock R j t < k then newRow T R p j t
  else degree (join (T.par j t) (row M z (asN M t)))

def stage (T : Word M) (R : M.obj) (j k : N M) (p : M.obj) (z : Real M) :=
  graphOn M (T.rows j) (stageRow T R j k p z)

theorem stageRowV (T : Word M) (R : M.obj) (j : N M) {k : Γ → N M}
    {p t : Γ → M.obj} {z : Γ → Real M}
    (hk : Num A k) (hp : V A p) (hz : RV A z) (ht : V A t) :
    V A (fun x => stageRow T R j (k x) (p x) (z x) (t x)) := by
  have u := (V.const R).rd ((V.const j.v).ord ht)
  exact V.ite ((Num.norm (IU881.firstV u)).lt hk) (newRowV T R hp (Num.const _) ht)
    (V.degree (joinV (RV.view ((V.const _).rd ht)) (rowV hz (Num.norm ht))))

theorem stageV (T : Word M) (R : M.obj) (j : N M) {k : Γ → N M}
    {p : Γ → M.obj} {z : Γ → Real M} (hk : Num A k) (hp : V A p) (hz : RV A z) :
    V A (fun x => stage T R j (k x) (p x) (z x)) :=
  vgraph (V.const _) (stageRowV T R j hk.up hp.up hz.up (V.last _))

theorem graphs_equal {X : M.obj} {f g : M.obj → M.obj} (a : V (base M) f)
    (b : V (base M) g) (e : ∀ t, M.mem t X → f t = g t) : graphOn M X f = graphOn M X g := by
  apply M.ext
  intro x
  rw [mem_graph _ a,mem_graph _ b]
  exact exists_congr fun t => and_congr_right fun h => by rw [e _ h]

theorem stage_initial (T : Word M) (R p : M.obj) (z : Real M)
    (h : ∀ t, M.mem t (T.rows j) → k ≤ whichBlock R j t) :
    stage T R j k p z = vector M (T.rows j) (read M T.params j.v) z := by
  apply graphs_equal (stageRowV T R j (Num.const k) (V.const p) (RV.const z) (V.root M))
    (V.degree (joinV (RV.view ((V.const _).rd (V.root M)))
      (rowV (RV.const _) (Num.norm (V.root M)))))
  intro t ht
  rw [stageRow,ite_eq_right (nlt (h t ht))]
  rfl

theorem stage_final (T : Word M) (R C p : M.obj) (z : Real M) (l : M.mem j.v T.tags)
    (h : ∀ t, M.mem t (T.rows j) → whichBlock R j t < k) :
    stage T R j k p z = newBlock T R C p j := by
  rw [newBlock,ite_eq_left l]
  apply graphs_equal (stageRowV T R j (Num.const k) (V.const p) (RV.const z) (V.root M))
    (newRowV T R (V.const p) (Num.const j) (V.root M))
  intro t ht
  rw [stageRow,ite_eq_left (h t ht)]

theorem prior_row (e : whichBlock R j t < k) (T : Word M) (p x : M.obj) :
    newRow T R (snoc k p x) j t = newRow T R p j t := by
  unfold newRow
  rw [snoc_read _ _ e]

theorem idle_stage (p x : M.obj) (y : Real M)
    (idle : ∀ t, M.mem t (T.rows j) → whichBlock R j t ≠ k) :
    stage T R j (S k) (snoc k p x) y = stage T R j k p y := by
  apply graphs_equal (stageRowV _ _ _ (Num.const _) (V.const _) (RV.const _) (V.root M))
    (stageRowV _ _ _ (Num.const _) (V.const _) (RV.const _) (V.root M))
  intro t ht
  unfold stageRow
  by_cases e : whichBlock R j t < k
  · rw [ite_eq_left (trans e (next _)),ite_eq_left e,prior_row e]
  · have u : ¬ whichBlock R j t < S k :=
      fun a => (ltS.mp a).elim (idle _ ht) e
    rw [ite_eq_right u,ite_eq_right e]

theorem active_stage (m : Matching W T R C) (h : M.mem j.v T.tags) (k : N M)
    (p : M.obj) (x y : Real M) :
    stage T R j (S k) (snoc k p (vector M (W.rows k) (read M W.params k.v) x)) y =
      stage T R j k p (fill (useHere T R j k) (rowSource R j) x y) := by
  apply graphs_equal (stageRowV _ _ _ (Num.const _) (V.const _) (RV.const _) (V.root M))
    (stageRowV _ _ _ (Num.const _) (V.const _) (RV.const _) (V.root M))
  intro t ht
  have a : T.site j t := ⟨T.tagged _ h,h,ht⟩
  have b := (m.random _ _ a).2.2
  have r : (asN M t).v = t := congrArg N.v (asN_v (⟨t,site_nat a⟩ : N M))
  unfold stageRow
  rcases split_lt (whichBlock R j t) k with u|u
  · rw [ite_eq_left (trans u (next _)),ite_eq_left u,prior_row u]
  rw [ite_eq_right (nlt u)]
  rcases u with e|l
  · have w : useHere T R j k (asN M t) := by unfold useHere; rw [r]; exact ⟨ht,e.symm⟩
    rw [ite_eq_left (ltS.mpr (Or.inl e.symm))]
    subst k
    rw [newRow,snoc_last,vector_get _ _ b.1.2.2,
      fill_here (useD _ _ _ _) (rowSource_in _ _) w,rowSource,r]
    exact attach_translate b.2 _
  · have w : ¬ useHere T R j k (asN M t) := by
      unfold useHere
      rw [r]
      exact fun z => ne_of_lt l z.2.symm
    rw [ite_eq_right (nlt (Sle.mpr l)),fill_else (useD _ _ _ _) (rowSource_in _ _) w]

end IU891.Ordered
