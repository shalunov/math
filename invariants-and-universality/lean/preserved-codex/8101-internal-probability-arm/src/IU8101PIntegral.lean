import IU8101PQuadrature
open IU16410 IU823FO IU8111 Classical
open IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw
open IU862.Native.Bridge
noncomputable section
namespace IU8101.FO.Probability
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 4200000
set_option maxRecDepth 6100

variable {X Dm C R I J μ ν ξ ζ E B : M.obj} {f g : M.obj → M.obj}

theorem vScaledCode {q : Γ → M.obj} {i : Γ → N M} (v : V A q) (n : Num A i) :
    V A (fun t => qCode (scaleBy (qRead M (q t)) (i t))) :=
  ((numTimes (numQReadNum v) n.s).cp (numQReadDen v)).v

theorem vMeshLow (B : M.obj) (w : Internal M f) {q : Γ → M.obj} {i : Γ → N M}
    (v : V A q) (n : Num A i) :
    V A (fun t => low M B f (qRead M (q t)) (i t)) :=
  vPart (V.const _) (((vScaledCode v n).up.up.mem (w (V.last _))).neg)

theorem vMeshSum (B ξ : M.obj) (w : Internal M f) {q : Γ → M.obj} (v : V A q) :
    V A (fun t => lowerSum M B ξ f (qRead M (q t))) := by
  apply vSumTo _ (numQReadDen v)
  apply vTab (V.const _)
  have n := Num.norm (V.last A.up.up)
  apply vCutOp true ((V.const _).rd (vClopenDiff (vMeshLow B w v.up.up.up n.s)
    (vMeshLow B w v.up.up.up n)))
  have y := vRationalCutRead (vScaledCode v.up.up.up n)
  simp only [qRead_code] at y
  exact y

def meshSums (M : Model.{u}) (B ξ : M.obj) (f : M.obj → M.obj) :=
  tab M M.omega fun i => lowerSum M B ξ f (qRead M i)

def integral (M : Model.{u}) (B ξ : M.obj) (f : M.obj → M.obj) :=
  UnionValues M (meshSums M B ξ f)

theorem integral_spec (B ξ : M.obj) (v : Internal M f) (x : M.obj) :
    M.mem x (integral M B ξ f) ↔ ∃ r : QPos M, M.mem x (lowerSum M B ξ f r) := by
  have e := (tab_spec M.omega (vMeshSum B ξ v (V.root M))).2
  rw [integral,unionValues_spec]
  unfold meshSums
  constructor
  · rintro ⟨i,h⟩
    rw [e _ i.ok] at h
    exact ⟨_,h⟩
  rintro ⟨r,h⟩
  refine ⟨cp r.num r.den,?_⟩
  have a : M.mem (qCode r) M.omega := (cp r.num r.den).ok
  change M.mem x (read M (tab M M.omega (fun i => lowerSum M B ξ f (qRead M i))) (qCode r))
  rwa [e _ a,qRead_code]

theorem integral_congr (v : Internal M f) (w : Internal M g)
    (e : ∀ x, M.mem x B → f x = g x) (ξ : M.obj) : integral M B ξ f = integral M B ξ g := by
  have y (r : QPos M) (i : N M) : low M B f r i = low M B g r i := by
    apply M.ext
    intro x
    rw [low_spec _ v,low_spec _ w]
    exact and_congr_right fun h => by rw [e x h]
  have d (r : QPos M) : steps M B ξ f r = steps M B ξ g r := by
    apply On.ext (steps_spec B ξ v r).1 (steps_spec B ξ w r).1
    intro x h
    rw [(steps_spec B ξ v r).2 ⟨x,h⟩,(steps_spec B ξ w r).2 ⟨x,h⟩,band,band,y,y]
  apply M.ext
  intro x
  rw [integral_spec _ _ v,integral_spec _ _ w]
  exact exists_congr fun r => by rw [lowerSum,lowerSum,d]

theorem fubini_integral (ad : AD M) (p : Codes M X Dm C R) (s : Supplied M X Dm μ)
    (a : Split M I J) (m : ProductLaw M X Dm μ M.omega ν)
    (h : ProductLaw M X Dm μ I ξ) (t : ProductLaw M X Dm μ J ζ)
    (e : Event (piChart M X Dm M.omega) E) :
    read M ν E = integral M (Part M X I) ξ (mass M X I J ζ E) := by
  apply M.ext
  intro x
  rw [integral_spec _ _ (mass_internal _ _ _ _ _)]
  constructor
  · intro hx
    have y := m.1.cuts _ e
    have u := qCode_read (((numerical_cut_spec _).mp y).1 _ hx)
    have b : cutHas (read M ν E) (qRead M x) := by rwa [cutHas,u]
    obtain ⟨q,z,l⟩ := numerical_cut_round y b
    let r := qSub q (qRead M x) l
    obtain ⟨w,_,k⟩ := lowerSum_bounds ad p s a m h t e r
    refine ⟨r,?_⟩
    by_contra j
    have c := sub_rational w (r:=qRead M x) (by rwa [cutHas,u])
    have d := cut_add_mono w (rationalCut_mem r) (rationalCut_mem _) (rationalCut_mem r) c (fun _ g' => g')
    rw [cutAdd_comm (rationalCut_mem _) (rationalCut_mem r),cut_add_rational,
      rationalCut_congr (q_sub_add _ _ l)] at d
    exact qLt_irrefl q ((rationalCut_has _ _).mp (d _ (k _ z)))
  rintro ⟨r,b⟩
  exact (lowerSum_bounds ad p s a m h t e r).2.1 _ b

theorem fixed_law_fubini (ad : AD M) (p : Codes M X Dm C R) (s : Supplied M X Dm μ)
    (a : Split M I J) (m : ProductLaw M X Dm μ M.omega ν)
    (h : ProductLaw M X Dm μ I ξ) (t : ProductLaw M X Dm μ J ζ)
    (e : Event (piChart M X Dm M.omega) E) :
    (∃ H, IU882.Maps M (Part M X I) (NumberCuts M) H ∧ Levels (piChart M X Dm I) (read M H) ∧
      (∀ x, M.mem x (Part M X I) → read M H x = read M ζ (sectionAt M X I J E x)) ∧
      read M ν E = integral M (Part M X I) ξ (read M H)) ∧
    Event (piChart M X Dm I) (positiveHeads M X I J ζ E) ∧
    (∀ x, M.mem x (positiveHeads M X I J ζ E) ↔ M.mem x (Part M X I) ∧
       PositiveCut M (read M ζ (sectionAt M X I J E x))) ∧
    (PositiveCut M (read M ν E) ↔ PositiveCut M (read M ξ (positiveHeads M X I J ζ E))) := by
  obtain ⟨⟨H,b,l,w⟩,k,y⟩ := section_law_graph p a t.1 e
  refine ⟨⟨H,b,l,w,?_⟩,k,y,fubini_positive ad p s a m h t e⟩
  exact (fubini_integral ad p s a m h t e).trans
    (integral_congr (mass_internal _ _ _ _ _) (fun v => (V.const H).rd v) (fun x g' => (w x g').symm) ξ)

end IU8101.FO.Probability
