import IU862NativeProductFold

/-! The finite cylinder values of the independent product, built by
replacement from arbitrary supplied same-model row measures. -/
open IU16410 IU823FO IU882 Classical
noncomputable section
namespace IU862.Native.Iteration.Raw
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3800000
set_option maxRecDepth 5500

structure RowCylinderMeasures (M : Model.{u}) (Borel T one add laws : M.obj) : Prop where
  row_maps : Maps M M.omega (MapSpace M Borel T) laws
  has_cyl : ∀ n : N M, ∀ x : Real M, M.mem (TapeCylinder M n x) Borel
  mass_one : ∀ i : N M, read M (read M laws i.v) (C M) = one
  disjoint_add : ∀ (i : N M) {E F G : M.obj},
    M.mem E Borel → M.mem F Borel → M.mem G Borel →
    (∀ y, M.mem y E ↔ M.mem y F ∨ M.mem y G) →
    (∀ y, ¬ (M.mem y F ∧ M.mem y G)) →
    read M (read M laws i.v) E =
      Apply2 M add (read M (read M laws i.v) F) (read M (read M laws i.v) G)

def RowWeights (M : Model.{u}) (laws : M.obj) (n : N M) (x : Real M) :=
  InternalGraph M M.omega (fun i => read M (read M laws i) (RowEvent M n (asN M i) x))

variable {Γ : Type u} {A : Ctx M Γ}

theorem rowWeights_graph (laws : M.obj) (n : N M) (x : Real M) :
    GraphOn M M.omega (RowWeights M laws n x)
      (fun i => read M (read M laws i) (RowEvent M n (asN M i) x)) := by
  let i := V.root M
  exact internal_graph_spec
    (((V.const laws).rd i).rd (vRowEvent (Num.const n) (Num.norm i) (RV.const x)))

theorem rowWeights_read (laws : M.obj) (n i : N M) (x : Real M) :
    read M (RowWeights M laws n x) i.v =
      read M (read M laws i.v) (RowEvent M n i x) := by
  rw [at_read (rowWeights_graph laws n x) i.ok,asN_v]

theorem vRowWeights (laws : M.obj) {n : Γ → N M} {x : Γ → Real M}
    (dn : Num A n) (dx : RV A x) :
    V A (fun t => RowWeights M laws (n t) (x t)) := by
  apply V.spec (r:=fun t G => GraphOn M M.omega G
    (fun i => read M (read M laws i) (RowEvent M (n t) (asN M i) (x t))))
  · unfold GraphOn
    apply D.all
    apply D.iff ((V.last _).mem (V.last A).up)
    apply D.ex
    let i := V.last A.up.up
    exact (i.mem (V.const _)).and ((V.last A.up).up.eq
      (i.ord (((V.const laws).rd i).rd (vRowEvent dn.up.up.up (Num.norm i) dx.up.up.up))))
  · exact fun t G => ⟨fun h => M.ext _ _ fun z => (h z).trans (rowWeights_graph _ _ _ z).symm,
      by rintro rfl; exact rowWeights_graph _ _ _⟩

theorem rowEvent_borel {Borel T one add laws : M.obj}
    (μ : RowCylinderMeasures M Borel T one add laws) (n i : N M) (x : Real M) :
    M.mem (RowEvent M n i x) Borel := by
  obtain ⟨j,e⟩ := rowEvent_is_cylinder n i x
  rw [e]
  exact μ.has_cyl _ _

theorem rowWeights_maps {Borel T one add laws : M.obj}
    (μ : RowCylinderMeasures M Borel T one add laws) (n : N M) (x : Real M) :
    Maps M M.omega T (RowWeights M laws n x) := by
  apply maps_of_graph (rowWeights_graph _ _ _)
  intro i hi
  let j : N M := ⟨i,hi⟩
  have vals := ((mapSpace_spec _ _ _).mp (μ.row_maps.2 i hi)).2
    _ (rowEvent_borel μ n j x)
  change M.mem (read M (read M laws i) (RowEvent M n (asN M j.v) x)) T
  rwa [asN_v]

def PrefixWeight (M : Model.{u}) (T one mul laws : M.obj) (n : N M) (x : Real M) :=
  FoldProduct M T one mul (RowWeights M laws n x) n

theorem vPrefixWeight (T one mul laws : M.obj) {n : Γ → N M} {x : Γ → Real M}
    (dn : Num A n) (dx : RV A x) :
    V A (fun t => PrefixWeight M T one mul laws (n t) (x t)) :=
  vFoldProduct T one mul (vRowWeights laws dn dx) dn

theorem prefixWeight_eq {Borel T one add mul laws : M.obj}
    (op : ScalarProduct M T one add mul) (μ : RowCylinderMeasures M Borel T one add laws)
    {n : N M} {x y : Real M} (h : TapePrefix M n x y) :
    PrefixWeight M T one mul laws n x = PrefixWeight M T one mul laws n y := by
  unfold PrefixWeight
  apply fold_congr op (rowWeights_maps μ n x) (rowWeights_maps μ n y)
  intro i _
  rw [rowWeights_read,rowWeights_read,tapePrefix_same_rows h]

theorem prefixWeight_binary {Borel T one add mul laws : M.obj}
    (op : ScalarProduct M T one add mul) (μ : RowCylinderMeasures M Borel T one add laws)
    (n : N M) (x : Real M) :
    PrefixWeight M T one mul laws n x =
     Apply2 M add (PrefixWeight M T one mul laws (S n) (ChildTape M x n 0))
                  (PrefixWeight M T one mul laws (S n) (ChildTape M x n 1)) := by
  let P := RowWeights M laws n x
  let F := RowWeights M laws (S n) (ChildTape M x n 0)
  let G := RowWeights M laws (S n) (ChildTape M x n 1)
  have extend : FoldProduct M T one mul P (S n) = PrefixWeight M T one mul laws n x := by
    change FoldProduct M T one mul (RowWeights M laws n x) (S n) = _
    rw [fold_succ op (rowWeights_maps μ n x),rowWeights_read,rowEvent_full (refl n),μ.mass_one]
    exact op.mul_one (fold_mem op (rowWeights_maps μ n x) n)
  have active : lo n < S n := by
    apply ltS.mpr
    simpa only [cp_undo_internal] using cpL (lo n) (hi n)
  rw [← extend]
  apply fold_split_at op (rowWeights_maps μ _ _) (rowWeights_maps μ _ _) (rowWeights_maps μ _ _)
    (lo n) (S n) active
  · intro k ne
    change read M (RowWeights M laws n x) k.v =
      read M (RowWeights M laws (S n) (ChildTape M x n 0)) k.v ∧
      read M (RowWeights M laws n x) k.v =
      read M (RowWeights M laws (S n) (ChildTape M x n 1)) k.v
    simp [rowWeights_read,rowEvent_step_unaffected x ne]
  · change read M (RowWeights M laws n x) (lo n).v = Apply2 M add
      (read M (RowWeights M laws (S n) (ChildTape M x n 0)) (lo n).v)
      (read M (RowWeights M laws (S n) (ChildTape M x n 1)) (lo n).v)
    simp only [rowWeights_read]
    exact μ.disjoint_add _ (rowEvent_borel μ _ _ _) (rowEvent_borel μ _ _ _)
      (rowEvent_borel μ _ _ _) (rowEvent_binary_partition x n) (rowEvent_binary_disjoint x n)

def WeightDomain (M : Model.{u}) := ProdObj M M.omega (C M)

def CylinderWeightGraph (M : Model.{u}) (T one mul laws : M.obj) :=
  InternalGraph M (WeightDomain M) (fun q =>
    PrefixWeight M T one mul laws (asN M (First M q)) (view M (Second M q)))

theorem cylinderWeight_graph (T one mul laws : M.obj) :
    GraphOn M (WeightDomain M) (CylinderWeightGraph M T one mul laws)
      (fun q => PrefixWeight M T one mul laws (asN M (First M q)) (view M (Second M q))) :=
  internal_graph_spec (vPrefixWeight T one mul laws
    (Num.norm (vFirst (V.root M))) (RV.view (vSecond (V.root M))))

theorem cylinderWeight_read (T one mul laws : M.obj) (n : N M) (x : Real M) :
    read M (CylinderWeightGraph M T one mul laws) (M.ordered n.v x.v) =
      PrefixWeight M T one mul laws n x := by
  have c : M.mem x.v (C M) := (C_spec _).mpr ⟨_,rfl⟩
  rw [at_read (cylinderWeight_graph _ _ _ _) (pair_mem n.ok c),first_ord,second_ord,asN_v,view_eq]

theorem cylinderWeight_maps {Borel T one add mul laws : M.obj}
    (op : ScalarProduct M T one add mul) (μ : RowCylinderMeasures M Borel T one add laws) :
    Maps M (WeightDomain M) T (CylinderWeightGraph M T one mul laws) := by
  apply maps_of_graph (cylinderWeight_graph _ _ _ _)
  intro k _
  exact fold_mem op (rowWeights_maps μ _ _) _

def ProjectiveCylinders (M : Model.{u}) (T one add g : M.obj) :=
  Maps M (WeightDomain M) T g ∧
  (∀ x : Real M, read M g (M.ordered (0 : N M).v x.v) = one) ∧
  (∀ (n : N M) (x y : Real M), TapePrefix M n x y →
    read M g (M.ordered n.v x.v) = read M g (M.ordered n.v y.v)) ∧
  (∀ (n : N M) (x : Real M), read M g (M.ordered n.v x.v) =
    Apply2 M add (read M g (M.ordered (S n).v (ChildTape M x n 0).v))
                 (read M g (M.ordered (S n).v (ChildTape M x n 1).v)))

theorem independent_projective_cylinders {Borel T one add mul laws : M.obj}
    (op : ScalarProduct M T one add mul) (μ : RowCylinderMeasures M Borel T one add laws) :
    ProjectiveCylinders M T one add (CylinderWeightGraph M T one mul laws) := by
  refine ⟨cylinderWeight_maps op μ,?_,?_,?_⟩
  · intro x
    rw [cylinderWeight_read]
    exact fold_zero op (rowWeights_maps μ 0 x)
  · intro n x y e
    rw [cylinderWeight_read,cylinderWeight_read]
    exact prefixWeight_eq op μ e
  · intro n x
    simp only [cylinderWeight_read]
    exact prefixWeight_binary op μ n x

end IU862.Native.Iteration.Raw
end
