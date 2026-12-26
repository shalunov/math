import IU311Fibre
open IU16410 IU823FO
noncomputable section
namespace IU311Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000


variable {I ar L e P K : M.obj}

def TestCell (M : Model.{u}) (I ar L e : M.obj) (q : N M) (x : M.obj) :=
  ∀ a, OrdSeq M I (lo (hi q)) a →
    RegularAt M (lo q).v (Active M I ar L e (lo (hi q)).v a
      (roleDomain M (lo (hi q)) (hi (hi q)))) x

syntax "cellStep" : tactic
macro_rules
 | `(tactic| cellStep) => `(tactic| first
   | with_reducible apply cellActiveD | with_reducible apply dOrdSeq
   | with_reducible apply vRoleDomain | with_reducible apply dOpen
   | with_reducible apply dResidual | s311)
macro "cellDef" : tactic => `(tactic| repeat' cellStep)

theorem testCell_def (I ar L e : M.obj) :
    D (base M).up (fun t => TestCell M I ar L e (asN M t.1) t.2) := by
  unfold TestCell RegularAt Around
  cellDef

theorem testCell_generic (ad : AD M) (hI : M.Ordinal I)
    (ar L e : M.obj) (q : N M) :
    Residual M (lo q).v M.empty (TestCell M I ar L e q) := by
  obtain ⟨fi,fn'⟩ := numeralNumber_spec (lo q)
  apply finite_ordinal_sequences_residual ad fi fn' hI (lo (hi q))
    (fun a x => RegularAt M (lo q).v (Active M I ar L e (lo (hi q)).v a
      (roleDomain M (lo (hi q)) (hi (hi q)))) x)
  · unfold RegularAt Around
    cellDef
  intro a _
  exact stable_generic (marked_bp_of_AD ad (empty_mark _ _) fi fn') (by cellDef)

def UniformCells (M : Model.{u}) (I ar L e P : M.obj) :=
  ∀ m n : N M, ∀ a b, OrdSeq M I n a → M.sub b n.v → ∀ x, ArrayOn M m.v x →
    Injects M m.v x → (∀ i, M.mem i m.v → InPool M P (read M x i)) →
    RegularAt M m.v (Active M I ar L e n.v a b) x

theorem mask_word {n : N M} {b : M.obj} (hb : M.sub b n.v) :
    ∃ w : N M, roleDomain M n w = b := by
  obtain ⟨f,hf,he⟩ := map_exists b (V.root M)
  have loc : Locations M n.v b n.v f :=
    ⟨(small_nat _).subset hb,hb,hf,fun i j hi hj e => by rwa [he i hi,he j hj] at e,
      fun i hi => by rw [he i hi]; exact hb _ hi⟩
  obtain ⟨w,hw,_⟩ := encode_exact_roles loc (numeralNumber_spec n).1 (numeralNumber_spec n).2
  exact ⟨_,hw⟩

theorem simultaneous_cells (ad : AD M) (hI : M.Ordinal I) (ar L e : M.obj) :
    ∃ P K, Raw M P K ∧ UniformCells M I ar L e P := by
  obtain ⟨Dms,_,ed⟩ := map_exists M.omega (f:=fun i => (lo (asN M i)).v) (by obj311)
  obtain ⟨Ns,_,en⟩ := map_exists M.omega (f:=fun i => numeralNumber M (lo (asN M i)))
    (by apply vNumeralNumber; obj311)
  have dd (q : N M) : read M Dms q.v = (lo q).v := by rw [ed q.v q.ok,asN_v]
  have nn (q : N M) : read M Ns q.v = numeralNumber M (lo q) := by rw [en q.v q.ok,asN_v]
  have fi (q : N M) : Injects M (read M Dms q.v) (read M Ns q.v) := by
    rw [dd,nn]
    exact (numeralNumber_spec _).1
  have fn' (q : N M) : ∀ i, M.mem i (read M Dms q.v) →
      M.mem (read M (read M Ns q.v) i) M.omega := by
    rw [dd,nn]
    exact (numeralNumber_spec _).2
  let Q (q : M.obj) := TestCell M I ar L e (asN M q)
  have res (q : N M) : Residual M (read M Dms q.v) M.empty (Q q.v) := by
    unfold Q
    rw [dd,asN_v]
    exact testCell_generic ad hI _ _ _ _
  obtain ⟨G,_,test⟩ := actual_choose_varying_tests ad fi fn' Q (testCell_def I ar L e) res
  obtain ⟨P,K,_,raw,all⟩ := actual_family_raw_good_sections fi fn' (fun q => (test q).1)
  refine ⟨_,_,raw.raw,fun m n a b ha hb x hx inj pool => ?_⟩
  obtain ⟨w,rfl⟩ := mask_word hb
  let q := cp m (cp n w)
  have eq : read M Dms q.v = m.v := by rw [dd]; exact congrArg N.v (lo_cp _ _)
  have g := all q
  rw [eq] at g
  have hit := passed_finite_pool_board g (small_nat m) hx inj pool
  have out := (test q).2 x (eq.symm ▸ ⟨hx,empty_sub _⟩) hit
  simp only [Q,asN_v,q,TestCell,lo_cp,hi_cp] at out
  exact out _ ha

end IU311Internal
