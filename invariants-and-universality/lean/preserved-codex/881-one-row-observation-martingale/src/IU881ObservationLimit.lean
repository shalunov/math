import IU881ObservationNull

/-! Rounded eventual lower limit on observation names. On the simultaneous
conull set the two rational tests for order convergence hold, including
at zero and one. -/
open IU16410 IU823FO Classical
noncomputable section
namespace IU881.Freeze
open IU821FO IU862.Native.Arithmetic IU862.Native.Iteration.Raw IU862.Native.Bridge
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 5500000
set_option maxRecDepth 6000
variable {G B μ : M.obj} {p x : Real M} {a : N M} {q r : QPos M}
         {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M} {y : Γ → Real M} {f : Γ → M.obj}

def latePrice (M : Model.{u}) (G B μ : M.obj) (a : N M) (y : Real M) (r : QPos M) :=
  ∃ n, ∀ k, n ≤ k → cutHas (priceOn M G B μ a y k) r

def lowerPrice (M : Model.{u}) (G B μ : M.obj) (a : N M) (y : Real M) (q : QPos M) :=
  ∃ i : N M, QLt q (qRead M i.v) ∧ latePrice M G B μ a y (qRead M i.v)

def limitPrice (M : Model.{u}) (G B μ : M.obj) (a : N M) (y : Real M) :=
  cut M (PositiveQ M) (fun t => lowerPrice M G B μ a y (qRead M t))

theorem qReadV (u : V A f) : V A (fun t => qCode (qRead M (f t))) :=
  ((numQReadNum u).cp (numQReadDen u)).v

theorem latePriceD (G B μ : M.obj) (u : Num A i) (v : RV A y) (z : V A f) :
    D A (fun t => latePrice M G B μ (i t) (y t) (qRead M (f t))) := by
  apply D.exN
  apply D.allN
  have n := (Num.norm (V.last A)).up
  have k := Num.norm (V.last A.up)
  exact (n.le k).imp ((qReadV z).up.up.mem (priceOnV G B μ u.up.up v.up.up k))

theorem lowerPriceD (G B μ : M.obj) (u : Num A i) (v : RV A y) (z : V A f) :
    D A (fun t => lowerPrice M G B μ (i t) (y t) (qRead M (f t))) := by
  apply D.exN
  have b := (Num.norm (V.last A)).v
  exact (dObjQLt z.up b).and (latePriceD G B μ u.up v.up b)

theorem limitPriceV (G B μ : M.obj) (u : Num A i) (v : RV A y) :
    V A (fun t => limitPrice M G B μ (i t) (y t)) :=
  vcut (V.const _) (lowerPriceD _ _ _ u.up v.up (V.last _))

theorem limitPrice_mem (G B μ : M.obj) (a : N M) (y : Real M) (z : M.obj) :
    M.mem z (limitPrice M G B μ a y) ↔ M.mem z (PositiveQ M) ∧
      lowerPrice M G B μ a y (qRead M z) :=
  mem_cut _ (lowerPriceD _ _ _ (Num.const a) (RV.const y) (V.root M)) _

theorem limitPrice_has (G B μ : M.obj) (a : N M) (y : Real M) (q : QPos M) :
    cutHas (limitPrice M G B μ a y) q ↔
    ∃ r, QLt q r ∧ latePrice M G B μ a y r := by
  rw [cutHas,limitPrice_mem,qRead_code,and_iff_right (qCode_mem q)]
  constructor
  · rintro ⟨i,u,v⟩; exact ⟨_,u,v⟩
  rintro ⟨r,u,v⟩
  exact ⟨cp r.num r.den,by change QLt q (qRead M (qCode r)); rwa [qRead_code],
    by change latePrice M G B μ a y (qRead M (qCode r)); rwa [qRead_code]⟩

theorem limit_cut (G B μ : M.obj) (a : N M) (y : Real M) :
    M.mem (limitPrice M G B μ a y) (NumberCuts M) := by
  apply (numerical_cut_spec _).mpr
  refine ⟨fun _ h => ((limitPrice_mem _ _ _ _ _ _).mp h).1,?_,?_⟩
  · intro x z hx hz u
    obtain ⟨v,i,b,t⟩ := (limitPrice_mem _ _ _ _ _ _).mp hz
    exact (limitPrice_mem _ _ _ _ _ _).mpr
      ⟨hx,i,qLt_trans ((fractionOrder_cmp_read hx v).mp u) b,t⟩
  intro x hx
  obtain ⟨v,i,b,t⟩ := (limitPrice_mem _ _ _ _ _ _).mp hx
  obtain ⟨q,d,h⟩ := q_dense b
  refine ⟨qCode q,(limitPrice_has _ _ _ _ _ _).mpr ⟨_,h,t⟩,?_⟩
  exact (fractionOrder_cmp_read v (qCode_mem q)).mpr (by rwa [qRead_code])

theorem limit_bound (m : NativeFair M μ) (e : obstructs p G B) (a : N M) (y : Real M) :
    M.sub (limitPrice M G B μ a y) (CutOne M) := by
  intro x hx
  obtain ⟨v,i,b,n,t⟩ := (limitPrice_mem _ _ _ _ _ _).mp hx
  rw [← qCode_read v]
  have u := (prediction_spec m e a (Cyl y n)).2.2.1 _ (t n (refl n))
  exact numerical_cut_down (cutOne_mem M) u b

def limitGraph (M : Model.{u}) (G B μ : M.obj) (a : N M) :=
  graphOn M (IU882.C M) fun t => limitPrice M G B μ a (view M t)

theorem limit_graph (G B μ : M.obj) (a : N M) :
    Maps M (IU882.C M) (NumberCuts M) (limitGraph M G B μ a) ∧
    ∀ y : Real M, read M (limitGraph M G B μ a) y.v = limitPrice M G B μ a y := by
  have d := limitPriceV G B μ (Num.const a) (RV.view (V.root M))
  refine ⟨maps_graph d (fun _ _ => limit_cut _ _ _ _ _),fun y => ?_⟩
  have k : M.mem y.v (IU882.C M) := (M.power_spec _ _).mpr y.sub
  rw [limitGraph,rd_graph d k,view_eq]

def tendsToCut (M : Model.{u}) (f : N M → M.obj) (L : M.obj) :=
  (∀ q, cutHas L q → ∃ n, ∀ k, n ≤ k → cutHas (f k) q) ∧
  ∀ q r, QLt q r → ¬ cutHas L q → ∃ n, ∀ k, n ≤ k → ¬ cutHas (f k) r

theorem stable_limit (m : NativeFair M μ) (e : obstructs p G B)
    (h : ¬ unstable M G B μ x) (a : N M) :
    tendsToCut M (priceOn M G B μ a (observation M G B x))
      (limitPrice M G B μ a (observation M G B x)) := by
  let y := observation M G B x
  constructor
  · intro q b
    obtain ⟨r,u,n,t⟩ := (limitPrice_has _ _ _ _ _ _).mp b
    exact ⟨n,fun k v => numerical_cut_down (prediction_spec m e a (Cyl y k)).1 (t k v) u⟩
  intro q r u b
  obtain ⟨s,qs,sr⟩ := q_dense u
  apply Classical.byContradiction
  intro bad
  have l : visits M G B μ a s false x := by
    intro n
    apply Classical.byContradiction
    intro no
    exact b ((limitPrice_has _ _ _ _ _ _).mpr ⟨s,qs,n,fun k nk =>
      Classical.byContradiction fun z => no ⟨k,nk,z⟩⟩)
  have v : visits M G B μ a r true x := by
    intro n
    exact Classical.byContradiction fun no => bad ⟨n,fun k nk z => no ⟨k,nk,z⟩⟩
  apply h
  refine ⟨a,cp s.num s.den,cp r.num r.den,?_⟩
  change oscillates M G B μ a (qRead M (qCode s)) (qRead M (qCode r)) x
  rw [qRead_code,qRead_code]
  exact ⟨sr,l,v⟩

theorem observation_limit (m : NativeFair M μ) (e : obstructs p G B) :
    ∃ S, M.mem S (ActualBorel M) ∧ read M μ S = CutOne M ∧
      ∀ x : Real M, M.mem x.v S → ∀ a, tendsToCut M (priceOn M G B μ a (observation M G B x))
        (limitPrice M G B μ a (observation M G B x)) := by
  obtain ⟨b,z⟩ := unstable_zero m e
  have k := (actualBorel_sigma M).2.2.1 _ b
  refine ⟨_,k,?_,fun x hx => stable_limit m e (fun h =>
    ((clopenDiff_spec _ _ _).mp hx).2 ((tapeSet_real (unstableD _ _ _ _) x).mpr h))⟩
  have s := probability_complement_sum m.1 b
  rwa [z,cutAdd_comm (numerical_zero M) (m.1.1.2 _ k),cut_add_zero (m.1.1.2 _ k)] at s

end IU881.Freeze
