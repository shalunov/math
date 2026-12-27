import IU8101PReweight
open IU16410 IU823FO IU8111 Classical
open IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw
open IU862.Native.Bridge
noncomputable section
namespace IU8101.FO.Probability
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 4200000
set_option maxRecDepth 6100

variable {X Dm C R μ ν E Z U : M.obj}

def coreSet (M : Model.{u}) (X Dm C : M.obj) (r : Real M) :=
  back M (Part M X M.omega) (pack M Dm C M.omega) (ClopenDiff M (IU882.C M) (DecodeOpen M r))

theorem core_event (p : Codes M X Dm C R) (r : Real M) :
    Event (piChart M X Dm M.omega) (coreSet M X Dm C r) :=
  stream_native (pi_stream p _) (borel_diff_two (actualBorel_sigma M).2.1 (actualBorel_open (decodeOpen_open r)))

theorem core_exists (ad : AD M) (p : Codes M X Dm C R)
    (s : Supplied M X Dm μ) (m : ProductLaw M X Dm μ M.omega ν)
    (z : Event (piChart M X Dm M.omega) Z) (h : PositiveCut M (read M ν Z)) :
    ∃ r, M.sub (coreSet M X Dm C r) Z ∧ PositiveCut M (read M ν (coreSet M X Dm C r)) := by
  have a : M.sub M.omega M.omega := fun _ t => t
  let Y := back M (supported M X Dm C) (projection M X Dm C M.omega) Z
  have y : Native M Y := proj_native p a z
  let F := ClopenDiff M (IU882.C M) Y
  have f : Native M F := borel_diff_two (actualBorel_sigma M).2.1 y
  obtain ⟨G,g⟩ := approx_outside ad (bank_rows p s) f
  obtain ⟨x,t⟩ := h
  have b := pi_bound p a m.1 z x t
  let q := qRead M x
  let i := cp q.num q.den
  have eq : i.v = x := qCode_read ((rationalCut_spec _ _).mp b).1
  have o := g i
  rw [eq] at o
  obtain ⟨r,l⟩ := open_has_code o.1.1
  refine ⟨r,fun w u => ?_,(positive_iff _).mpr (fun no => ?_)⟩
  · rw [coreSet,back_spec (pi_stream p _).defn,clopenDiff_spec,l] at u
    apply (pull_image p z.1 w).mpr
    refine ⟨u.1,?_⟩
    by_contra j
    exact u.2.2 (o.1.2 _ ((clopenDiff_spec _ _ _).mpr ⟨u.2.1,j⟩))
  have e := borel_diff_two (actualBorel_open o.1.1) f
  apply outer_small ((bank_rows p s).law ad) f (actualBorel_open o.1.1) o.1.2 b o.2
  rw [←packed_joint ad p s m e]
  have w := core_event p r
  rw [←drop_null p a m.1 z w no] at t
  refine pi_mono p a m.1 (diff_event z w) (stream_native (pi_stream p _) e) ?_ _ t
  intro d hd
  obtain ⟨hz,nt⟩ := (clopenDiff_spec _ _ _).mp hd
  obtain ⟨hd',hy⟩ := (pull_image p z.1 _).mp hz
  refine (back_spec (pi_stream p _).defn _ _ _).mpr ⟨hd',(clopenDiff_spec _ _ _).mpr
    ⟨?_,fun l' => ((clopenDiff_spec _ _ _).mp l').2 hy⟩⟩
  by_contra no'
  apply nt
  rw [coreSet,back_spec (pi_stream p _).defn,clopenDiff_spec,l]
  exact ⟨hd',(IU882.C_spec _).mpr ⟨packed M _ _ _ _,rfl⟩,no'⟩

def rowSat (M : Model.{u}) (X E ν W : M.obj) (i : N M) :=
  Chart.part M (Part M X (single i)) (Sat M X E (single i) (good M X (single i) ν W))

def optionSet (M : Model.{u}) (X Dm C E ν : M.obj) (i : N M) (r : Real M) :=
  back M (read M X i.v) (tuple i) (rowSat M X E ν (coreSet M X Dm C r) i)

theorem vSingle {i : Γ → N M} (n : Num A i) : V A (fun t => single (i t)) :=
  vPart (V.const _) ((V.last _).eq n.v.up.up)

theorem vOptionSet (X Dm C E ν : M.obj) {i : Γ → N M} {r : Γ → Real M} (n : Num A i) (v : RV A r) :
    V A (fun t => optionSet M X Dm C E ν (i t) (r t)) := by
  have k : V A (fun t => coreSet M X Dm C (r t)) := by
    apply vPart (V.const _)
    exact (packV (V.const _) (V.const _) (V.const _) (V.last _)).mem
      (vClopenDiff (V.const _) (vDecodeOpen v).up.up)
  have b := vSingle n
  have y : V A (fun t => rowSat M X E ν (coreSet M X Dm C (r t)) (i t)) := by
    apply vPart (partV X b)
    apply D.ex
    let z := V.last A.up.up
    exact (z.mem (partV X b.up.up.up)).and (((qV (V.const _) (V.const _) b.up.up.up (V.last _).up).eq
      (qV (V.const _) (V.const _) b.up.up.up z)).and (z.mem (vGood _ _ b.up.up.up k.up.up.up)))
  apply vPart ((V.const X).rd n.v)
  exact (vTab b.up.up (V.last A.up).up.up.up).mem y.up.up

theorem rowSat_spec (X E ν W : M.obj) (i : N M) (x : M.obj) :
    M.mem x (rowSat M X E ν W i) ↔ M.mem x (Part M X (single i)) ∧
      Sat M X E (single i) (good M X (single i) ν W) x :=
  Chart.part_spec (satD _ _ _ _) _

theorem option_valid (ad : AD M) (c : CBER M X Dm C R E)
    (s : Supplied M X Dm μ) (m : ProductLaw M X Dm μ M.omega ν)
    (i : N M) (r : Real M) :
    let W := optionSet M X Dm C E ν i r
    Event (space M (read M X i.v) (read M Dm i.v)) W ∧
      Preserved M (read M X i.v) (read M E i.v) W := by
  let H := coreSet M X Dm C r
  have b := (good_event ad c.codes s m (single_split i).1 (core_event c.codes r)).1
  have a : M.sub (single i) (initial M (S i).v) := fun x h =>
    ((single_spec _ _).mp h).symm ▸ (lt_prefix _ _).mpr (next i)
  obtain ⟨T,t,l,j⟩ := finite_saturation ad c a ((bounded_chart c.codes a _).mpr b.2)
  have u : rowSat M X E ν H i = T := by
    apply M.ext
    intro x
    rw [rowSat_spec]
    exact ⟨fun z => (j x z.1).mpr z.2,fun z => ⟨t x z,(j x (t x z)).mp z⟩⟩
  have w : Event (piChart M X Dm (single i)) (rowSat M X E ν H i) := by
    rw [u]
    exact ⟨t,(bounded_chart c.codes a _).mp l⟩
  refine ⟨single_event i w,?_⟩
  intro x y hx hy e
  have eq : q M X E (single i) (tuple i x) = q M X E (single i) (tuple i y) := by
    apply (q_eq c.family (single_split i).1 (tuple_mem i hx) (tuple_mem i hy)).mpr
    intro z hz
    rwa [(single_spec _ _).mp hz,(tuple_spec _ _).2,(tuple_spec _ _).2]
  change M.mem x (optionSet M X Dm C E ν i r) ↔ M.mem y (optionSet M X Dm C E ν i r)
  rw [optionSet,back_spec (f:=tuple i) (singletonChart X Dm i).defn,
    back_spec (f:=tuple i) (singletonChart X Dm i).defn,and_iff_right hx,and_iff_right hy,
    rowSat_spec,rowSat_spec,and_iff_right (tuple_mem i hx),and_iff_right (tuple_mem i hy)]
  unfold Sat
  rw [eq]

end IU8101.FO.Probability
