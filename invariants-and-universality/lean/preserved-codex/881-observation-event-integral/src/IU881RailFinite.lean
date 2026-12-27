import IU881RailBounds
open IU16410 IU823FO Classical
noncomputable section
namespace IU881.Freeze
open IU821FO IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw IU862.Native.Bridge
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 6200000
set_option maxRecDepth 6400
variable {G B μ ν E X Y Z F L R T U H : M.obj} {p x : Real M} {a n w k : N M} {Dset : M.obj}
         {Γ : Type u} {A : Ctx M Γ} {i j : Γ → N M} {y : Γ → Real M} {f g : Γ → M.obj}
variable (d : HistoryData M) {b : N M}
variable {W P Q : Real M → M.obj}

/-- Both the set of integration and the rail may carry model parameters.
The last three bound variables are precision, bin and tape. -/
theorem railIntegralV {H : Γ → Real M → M.obj} (μ : M.obj) (u : V A f)
    (v : V A.up.up.up (fun t => H t.1.1.1 (view M t.2))) :
    V A (fun t => railIntegral (H t) μ (f t)) := by
  have m := Num.norm (V.last A)
  have i := Num.norm (V.last A.up)
  have upper {j : (Γ × M.obj) × M.obj → N M} (w : Num A.up.up j) :
      V A.up.up (fun t => railUpper (H t.1.1) (asN M t.1.2) (j t)) :=
    V.ite (w.eq (Num.const 0)) (V.const _)
      (vcut (V.const _) ((dyV m.up w.pred).up.mem v))
  have w : V A.up.up (fun t => railWeight (H t.1.1) μ (f t.1.1) (asN M t.1.2) (asN M t.2)) :=
    vCutOp true (gridV m.up i) ((V.const μ).rd
      (vTapeMeet u.up.up (vClopenDiff (upper i) (upper i.s))))
  have z : V A (fun t => wordGraph M (railSum (H t) μ (f t))) :=
    vgraph (V.const _) (vSumTo (vgraph (V.const _) w) (stretchD (Num.const _) m))
  apply V.spec (r:=fun t R => ∀ x, M.mem x R ↔ ∃ i : N M,
    M.mem x (read M (wordGraph M (railSum (H t) μ (f t))) i.v))
  · apply D.all
    have x := V.last A.up
    apply D.iff (x.mem (V.last A).up)
    apply D.exN
    exact x.up.mem (z.up.up.up.rd (Num.norm (V.last A.up.up)).v)
  exact fun _ _ => ⟨fun h => M.ext _ _ (fun t => (h t).trans (unionValues_spec _ _).symm),
    by rintro rfl; exact unionValues_spec _⟩

theorem rail_disjoint_sum (c : CutRails M W) (l : FiniteCutLaw M μ) (u : M.mem X (ActualBorel M))
    (v : M.mem Y (ActualBorel M)) (h : ∀ t, ¬ (M.mem t X ∧ M.mem t Y)) (m : N M) :
    railSum W μ (TapeUnion M X Y) m = CutAdd M (railSum W μ X m) (railSum W μ Y m) := by
  apply accEq (railPartial c l (borel_union_two u v) m)
    (accAdd (railPartial c l u m) (railPartial c l v m)) _ (pow m)
  intro i
  have e : railPiece W (TapeUnion M X Y) m i =
      TapeUnion M (railPiece W X m i) (railPiece W Y m i) := by
    apply M.ext
    intro t
    simp only [railPiece,tapeMeet_spec,tapeUnion_spec]
    exact or_and_right
  have a := rail_piece c u m i
  have b := rail_piece c v m i
  have j := law_add l a b (fun t w => h t
    ⟨((tapeMeet_spec _ _ _).mp w.1).1,((tapeMeet_spec _ _ _).mp w.2).1⟩)
  unfold railWeight
  rw [e,j,cut_left_distrib (grid_mem _ _) (l.1.2 _ a) (l.1.2 _ b)]

theorem rail_sup_add (c : CutRails M W) (l : FiniteCutLaw M μ) (u : M.mem E (ActualBorel M))
    (a : M.mem L (NumberCuts M)) (h : ∀ m, M.sub (CutAdd M (railSum W μ E m) L) Y) :
    M.sub (CutAdd M (railIntegral W μ E) L) Y := by
  have w := rail_sums c l u
  have b := rail_cut c l u
  apply add_union_bound (F:=wordGraph M (railSum W μ E)) a b (fun i => w.1.2 _ i.ok)
    (cutSup_of_union b)
  intro i
  rw [w.2]
  exact h i

theorem rail_finite (c : UnitRail M W) (l : FiniteCutLaw M μ) : FiniteAdd M (railIntegral W μ) := by
  refine ⟨fun v => railIntegralV (H:=fun _ => W) μ v (c.r.code (RV.view (V.last _))),
    rail_cut c.r l,?_,?_⟩
  · have h := rail_dom c l (borel_empty M)
    rw [l.2.1] at h
    exact eqSub h (subNil _)
  intro X Y a b h
  have u := borel_union_two a b
  have x := rail_cut c.r l a
  have y := rail_cut c.r l b
  apply eqSub
  · apply rail_le c.r l u
    intro i
    rw [rail_disjoint_sum c.r l a b h]
    exact cut_add_mono (railSum_cut c.r l a i) (railSum_cut c.r l b i) x y
      (rail_part_le c.r l a i) (rail_part_le c.r l b i)
  apply rail_sup_add c.r l a y
  intro i
  have p := railSum_cut c.r l a i
  rw [cutAdd_comm p y]
  apply rail_sup_add c.r l b p
  intro j
  rw [cutAdd_comm (railSum_cut c.r l b j) p]
  have inc {D : M.obj} (t : M.mem D (ActualBorel M)) {r s : N M} (e : r ≤ s) :
      M.sub (railSum W μ D r) (railSum W μ D s) := by
    have k := rail_increasing c.r l t r s e
    rwa [(rail_sums c.r l t).2,(rail_sums c.r l t).2] at k
  have k := rail_part_le c.r l u (plus i j)
  rw [rail_disjoint_sum c.r l a b h] at k
  exact subChain (cut_add_mono p (railSum_cut c.r l b j)
    (railSum_cut c.r l a _) (railSum_cut c.r l b _) (inc a (leP i j)) (inc b (leQ i j))) k

end IU881.Freeze
