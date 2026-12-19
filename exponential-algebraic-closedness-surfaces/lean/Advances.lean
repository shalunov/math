module
public import Solution
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
@[expose] public section

/- Fan -/
noncomputable section
open Set Filter Topology
namespace EAC.Tropical

variable {E F I : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

/-- Coordinates relative to a point of the relative interior. A facet has
a point where all other inequalities are strict. No simplicity assumption. -/
structure Cell (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  o : E
  S : Submodule ℝ E
  m : ℕ
  a : Fin m → E →L[ℝ] ℝ
  b : Fin m → ℝ
  pos : ∀ k, 0 < b k
  facet : ∀ k, ∃ v ∈ S, a k v = b k ∧ ∀ l, l ≠ k → a l v < b l

namespace Cell
variable (P : Cell E)
def carrier := {x : E | x-P.o ∈ P.S ∧ ∀ k, P.a k (x-P.o) ≤ P.b k}
def active (x : E) (k : Fin P.m) := P.a k (x-P.o) = P.b k
def Wall (x : E) (k : Fin P.m) :=
  x ∈ P.carrier ∧ P.active x k ∧ ∀ l, P.active x l → l = k
def tangent (k : Fin P.m) := {v : E | v ∈ P.S ∧ P.a k v = 0}

theorem closed : IsClosed P.carrier := by
  have he : P.carrier = {x | x-P.o ∈ P.S} ∩
      ⋂ k, {x | P.a k (x-P.o) ≤ P.b k} := by ext; simp [carrier]
  rw [he]
  exact (P.S.closed_of_finiteDimensional.preimage (continuous_id.sub continuous_const)).inter
    (isClosed_iInter fun k => isClosed_le (by fun_prop) continuous_const)

omit [FiniteDimensional ℝ E] in
/-- Only active inequalities constrain short rays. -/
theorem ray {x v : E} (hx : x ∈ P.carrier) (hv : v ∈ P.S)
    (hdir : ∀ k, P.active x k → P.a k v ≤ 0) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, x + t • v ∈ P.carrier := by
  have h : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ k, P.a k (x + t • v - P.o) ≤ P.b k := by
    rw [Filter.eventually_all]
    intro k
    rcases (hx.2 k).lt_or_eq with hlt | he
    · have hcont : Continuous (fun t : ℝ => P.a k (x+t • v-P.o)) := by fun_prop
      exact ((hcont.continuousWithinAt.tendsto.eventually_lt tendsto_const_nhds
        (by simpa using hlt : P.a k (x+(0:ℝ) • v-P.o) < P.b k))).mono
          fun _ ht => ht.le
    · filter_upwards [self_mem_nhdsWithin] with t ht
      rw [add_sub_right_comm, map_add, map_smul, smul_eq_mul, he]
      exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos
        (le_of_lt (show 0 < t from ht)) (hdir k he))
  filter_upwards [h] with t ht
  exact ⟨by rw [add_sub_right_comm]; exact P.S.add_mem hx.1 (P.S.smul_mem t hv),ht⟩

variable (N : E →L[ℝ] F)
def Good := ∀ v ∈ P.S, N v = 0 → v = 0
def Pure := Module.finrank ℝ P.S = Module.finrank ℝ F

variable (hd : P.Pure (F := F)) (hg : P.Good N)
def equiv (hd : P.Pure (F := F)) (hg : P.Good N) : P.S ≃L[ℝ] F :=
  (LinearEquiv.ofInjectiveOfFinrankEq (N.toLinearMap.comp P.S.subtype)
    (by
      intro x y h
      apply Subtype.ext
      exact sub_eq_zero.mp (hg (x-y) (x-y).property (by
        rw [map_sub,sub_eq_zero]; exact h))) hd).toContinuousLinearEquiv

def back (hd : P.Pure (F := F)) (hg : P.Good N) : F →L[ℝ] E :=
  P.S.subtypeL.comp (P.equiv N hd hg).symm.toContinuousLinearMap

theorem back_mem (u : F) : P.back N hd hg u ∈ P.S :=
  ((P.equiv N hd hg).symm u).property
@[simp] theorem forward_back (u : F) : N (P.back N hd hg u) = u :=
  (P.equiv N hd hg).apply_symm_apply u
theorem back_forward {v : E} (hv : v ∈ P.S) : P.back N hd hg (N v) = v :=
  congrArg Subtype.val ((P.equiv N hd hg).symm_apply_apply ⟨v,hv⟩)
end Cell

/-- Pointwise incidence form of Euclidean balancing. Each entry of u is
a positive weight times an inward unit normal. Only strict inwardness
and the vector sum are needed, so tangential modifications are allowed.
The list includes collapsed cells. -/
def Balanced (P : I → Cell E) : Prop :=
  ∀ i x k, (P i).Wall x k →
    ∃ (m : ℕ) (j : Fin m → I) (u : Fin m → E),
      (∑ r, u r) = 0 ∧ (∃ r, j r = i) ∧
      ∀ r, ∃ l, (P (j r)).Wall x l ∧ (P (j r)).tangent l = (P i).tangent k ∧
        u r ∈ (P (j r)).S ∧ (P (j r)).a l (u r) < 0

variable (P : I → Cell E) (N : E →L[ℝ] F)
def PureDim := ∀ i, (P i).Pure (F := F)
def retained := {x : E | ∃ i, (P i).Good N ∧ x ∈ (P i).carrier}

omit [FiniteDimensional ℝ F] in
theorem closed_retained [Finite I] : IsClosed (retained P N) := by
  have he : retained P N = ⋃ i : {i // (P i).Good N}, (P i.val).carrier := by
    ext x
    simp [retained]
  rw [he]
  exact isClosed_iUnion_of_finite (fun i => (P i.val).closed)

omit [FiniteDimensional ℝ E] in
theorem opposite {m : ℕ} (u : Fin m → E) (h : ∑ r, u r = 0)
    (f : E →L[ℝ] ℝ) (hn : ∃ i, f (u i) < 0) : ∃ j, 0 < f (u j) := by
  by_contra! hall
  obtain ⟨i,hi⟩ := hn
  have hlt := Finset.sum_neg' (s := Finset.univ) (f := fun j => f (u j))
    (fun j _ => hall j) ⟨i,Finset.mem_univ _,hi⟩
  rw [← map_sum,h,map_zero] at hlt
  exact lt_irrefl _ hlt


/- At an ordinary crossing the new cell cannot be collapsed. -/
omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem transverse {Q : Cell E} {l : Fin Q.m} {u : E} (hu : u ∈ Q.S)
    (hlu : Q.a l u < 0) (f : E →L[ℝ] ℝ) (hfu : 0 < f u)
    (hf : ∀ v ∈ Q.tangent l, f v = 0)
    (hk : ∀ v, N v = 0 → f v = 0)
    (hin : ∀ v ∈ Q.tangent l, N v = 0 → v = 0) : Q.Good N := by
  intro v hv hn
  let a := Q.a l v / Q.a l u
  have hd : v - a • u ∈ Q.tangent l := by
    refine ⟨Q.S.sub_mem hv (Q.S.smul_mem _ hu), ?_⟩
    rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ hlu.ne, sub_self]
  have he := hf _ hd
  rw [map_sub,map_smul,smul_eq_mul,hk _ hn,zero_sub,neg_eq_zero] at he
  have ha := (mul_eq_zero.mp he).resolve_right hfu.ne'
  rw [ha,zero_smul,sub_zero] at hd
  exact hin v hd hn

def Regular (h : F) (z : E) : Prop :=
  ∀ i, (P i).Good N → ∀ t : ℝ, ∀ x ∈ (P i).carrier, N x = N z + t • h →
    ∀ k l, (P i).active x k → (P i).active x l → l = k

/-- A regular straight line lifts for some positive time through the wall.
    The argument uses all incident cells before selecting a transverse one. -/
theorem continue_ray (dim : PureDim (F := F) P) (bal : Balanced P)
    {h : F} {z : E} (reg : Regular P N h z) {t : ℝ} {x : E}
    (hx : x ∈ retained P N) (he : N x = N z + t • h) :
    ∃ j, (P j).Good N ∧ ∃ v ∈ (P j).S, N v = h ∧
      ∀ᶠ r : ℝ in 𝓝[>] 0, x + r • v ∈ (P j).carrier := by
  obtain ⟨i,hi,hxi⟩ := hx
  let B := (P i).back N (dim i) hi
  have BN : ∀ v ∈ (P i).S, B (N v) = v :=
    fun _ hv => (P i).back_forward N (dim i) hi hv
  have NB : ∀ v, N (B v) = v := (P i).forward_back N (dim i) hi
  have Bs : ∀ v, B v ∈ (P i).S := (P i).back_mem N (dim i) hi
  by_cases ha : ∀ k, (P i).active x k → (P i).a k (B h) ≤ 0
  · exact ⟨i,hi,B h,Bs h,NB h,(P i).ray hxi (Bs h) ha⟩
  push Not at ha
  obtain ⟨k,hk,hk'⟩ := ha
  have hw : (P i).Wall x k := ⟨hxi,hk,fun l hl => reg i hi t x hxi he k l hk hl⟩
  obtain ⟨m,J,u,hsum,⟨s,hs⟩,faces⟩ := bal i x k hw
  let f := ((P i).a k).comp (B.comp N)
  have hneg : f (u s) < 0 := by
    have hh := faces s
    rw [hs] at hh
    obtain ⟨l,hl,_,hu,hul⟩ := hh
    have hlk := hw.2.2 l hl.2.1
    subst l
    change (P i).a k (B (N (u s))) < 0
    rwa [BN _ hu]
  obtain ⟨r,hr⟩ := opposite u hsum f ⟨s,hneg⟩
  obtain ⟨l,hl,heq,hu,hul⟩ := faces r
  have hj : (P (J r)).Good N := by
    apply transverse N hu hul f hr
    · intro v hv
      rw [heq] at hv
      change (P i).a k (B (N v)) = 0
      rw [BN _ hv.1]; exact hv.2
    · intro v hv
      change (P i).a k (B (N v)) = 0
      rw [hv,map_zero,map_zero]
    · intro v hv
      rw [heq] at hv
      exact hi v hv.1
  let a := (P i).a k (B h) / f (u r)
  have hap : 0 < a := div_pos hk' hr
  let w := B h - a • B (N (u r))
  have ht : w ∈ (P (J r)).tangent l := by
    rw [heq]
    refine ⟨(P i).S.sub_mem (Bs h) ((P i).S.smul_mem _ (Bs _)), ?_⟩
    unfold w
    rw [map_sub,map_smul,smul_eq_mul]
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ hr.ne').symm
  have hv := (P (J r)).S.add_mem ht.1 ((P (J r)).S.smul_mem a hu)
  refine ⟨J r,hj,w + a • u r,hv,?_,(P (J r)).ray hl.1 hv ?_⟩
  · unfold w
    rw [map_add,map_sub,map_smul,map_smul,NB,NB,sub_add_cancel]
  · intro k' hk''
    rw [hl.2.2 _ hk'',map_add,ht.2,zero_add,map_smul,smul_eq_mul]
    exact (mul_neg_of_pos_of_neg hap hul).le

/-- Bound on the inverse maps of exactly the retained cells. -/
def Bound (C : ℝ) := ∀ i, (P i).Good N → ∀ v ∈ (P i).S, ‖v‖ ≤ C * ‖N v‖

def Reach (C : ℝ) (z : E) (h : F) :=
  ∃ y ∈ retained P N, N (y-z) = h ∧ ‖y-z‖ ≤ C * ‖h‖

/-- Closedness in both the starting point and the target increment. -/
theorem reach_closed [Finite I] (dim : PureDim (F := F) P) (C : ℝ)
    {X : Type} [TopologicalSpace X] {z : X → E} {h : X → F}
    (hz : Continuous z) (hh : Continuous h) :
    IsClosed {t | Reach P N C (z t) (h t)} := by
  let J := {i // (P i).Good N}
  let y := fun (i : J) (t : X) => (P i.val).o +
    (P i.val).back N (dim i.val) i.property (N (z t) + h t - N (P i.val).o)
  have he : {t | Reach P N C (z t) (h t)} =
      ⋃ i : J, {t | y i t ∈ (P i.val).carrier} ∩ {t | ‖y i t - z t‖ ≤ C * ‖h t‖} := by
    ext t
    constructor
    · rintro ⟨v,⟨i,hi,hv⟩,hn,hl⟩
      have eq : y ⟨i,hi⟩ t = v := by
        rw [map_sub, sub_eq_iff_eq_add] at hn
        change (P i).o + (P i).back N (dim i) hi (N (z t) + h t - N (P i).o) = _
        rw [add_comm (N (z t)),← hn,← map_sub,(P i).back_forward N (dim i) hi hv.1,
          add_sub_cancel]
      exact mem_iUnion.mpr ⟨⟨i,hi⟩, by simp only [mem_inter_iff,mem_ofPred_eq,eq]; exact ⟨hv,hl⟩⟩
    · intro ht
      obtain ⟨i,hi,hl⟩ := mem_iUnion.mp ht
      refine ⟨y i t,⟨i.val,i.property,hi⟩,?_,hl⟩
      simp only [y,map_sub,map_add,Cell.forward_back]
      abel
  rw [he]
  apply isClosed_iUnion_of_finite
  intro i
  have hcy : Continuous (y i) := by unfold y; fun_prop
  exact ((P i.val).closed.preimage hcy).inter
    (isClosed_le (hcy.sub hz).norm (continuous_const.mul hh.norm))


theorem regular_reach [Finite I] (dim : PureDim (F := F) P) (bal : Balanced P)
    {C : ℝ} (bound : Bound P N C) {z : E} (hz : z ∈ retained P N) {h : F}
    (reg : Regular P N h z) : Reach P N C z h := by
  let s := {t : ℝ | Reach P N C z (t • h)}
  have hclosed : IsClosed s := reach_closed P N dim C continuous_const
    (continuous_id.smul continuous_const)
  have h0 : (0 : ℝ) ∈ s := ⟨z,hz,by simp,by simp⟩
  suffices h1 : Icc (0:ℝ) 1 ⊆ s by
    have hm : Reach P N C z ((1:ℝ) • h) := h1 (right_mem_Icc.mpr zero_le_one)
    simpa using hm
  apply (hclosed.inter isClosed_Icc).Icc_subset_of_forall_exists_gt h0
  rintro t ⟨⟨x,hx,he,hd⟩,ht,_⟩ y hy
  have he' : N x = N z + t • h := by
    rw [map_sub,sub_eq_iff_eq_add] at he
    exact he.trans (add_comm _ _)
  obtain ⟨i,hi,v,hv,hn,hr⟩ := continue_ray P N dim bal reg hx he'
  have hg : ∀ᶠ r : ℝ in 𝓝[>] 0, r < y-t :=
    (eventually_lt_nhds (sub_pos.mpr (show t < y from hy))).filter_mono nhdsWithin_le_nhds
  obtain ⟨r,hri,hrlt,hrp⟩ := (hr.and (hg.and (show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r from
    self_mem_nhdsWithin))).exists
  refine ⟨t+r,⟨x+r • v,⟨i,hi,hri⟩,?_,?_⟩,by exact ⟨by linarith, by linarith⟩⟩
  · rw [add_sub_right_comm,map_add,map_smul,he,hn,add_smul]
  · rw [add_sub_right_comm]
    apply (norm_add_le _ _).trans
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht] at hd
    have hv' := bound i hi v hv
    rw [hn] at hv'
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hrp,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (add_nonneg ht hrp.le)]
    exact (add_le_add hd (mul_le_mul_of_nonneg_left hv' hrp.le)).trans (le_of_eq (by ring))


/-- A line in a prescribed direction meeting two facets of one
retained cell must start in a proper affine hyperplane. -/
theorem obstruction (Q : Cell E) (hd : Q.Pure (F := F)) (hg : Q.Good N)
    (h : F) (k l : Fin Q.m) (hne : l ≠ k) :
    ∃ (f : F →L[ℝ] ℝ) (c : ℝ), (∃ d, f d ≠ c) ∧
    ∀ (w : F) (t : ℝ) (x : E), x ∈ Q.carrier → N x = w + t • h →
      Q.active x k → Q.active x l → f w = c := by
  let B := Q.back N hd hg
  let A := (Q.a k).comp B
  let D := (Q.a l).comp B
  have ha : ∀ v ∈ Q.S, A (N v) = Q.a k v := fun v hv =>
    congrArg (Q.a k) (Q.back_forward N hd hg hv)
  have hd' : ∀ v ∈ Q.S, D (N v) = Q.a l v := fun v hv =>
    congrArg (Q.a l) (Q.back_forward N hd hg hv)
  by_cases hz : A h = 0
  · refine ⟨A,Q.b k + A (N Q.o),⟨N Q.o,by linarith [Q.pos k]⟩,?_⟩
    intro w t x hx hn hk _
    have he := (ha _ hx.1).trans hk
    rw [map_sub,hn,map_sub,map_add,map_smul,hz,smul_zero,add_zero] at he
    exact sub_eq_iff_eq_add.mp he
  let f := A h • D - D h • A
  have fh : f h = 0 := by simp [f,mul_comm]
  refine ⟨f,A h * Q.b l - D h * Q.b k + f (N Q.o),?_,?_⟩
  · obtain ⟨v,hv,hk,hl⟩ := Q.facet k
    refine ⟨N v + N Q.o,?_⟩
    rw [map_add,ne_eq,add_left_inj]
    change A h * D (N v) - D h * A (N v) ≠ _
    rw [ha _ hv,hd' _ hv,hk]
    intro he
    exact (hl l hne).ne (mul_left_cancel₀ hz (sub_left_inj.mp he))
  · intro w t x hx hn hk hl
    have he : f (N (x-Q.o)) = A h * Q.b l - D h * Q.b k := by
      change A h * D (N (x-Q.o)) - D h * A (N (x-Q.o)) = _
      rw [(ha _ hx.1).trans hk,(hd' _ hx.1).trans hl]
    rw [map_sub,hn,map_sub,map_add,map_smul,fh,smul_zero,add_zero] at he
    exact sub_eq_iff_eq_add.mp he


theorem avoid_one (Q : Cell E) (hd : Q.Pure (F := F)) (hg : Q.Good N)
    (f : F →L[ℝ] ℝ) (c : ℝ) (hne : ∃ d, f d ≠ c)
    {U : Set E} (hU : IsOpen U) {x : E} (hx : x ∈ Q.carrier) (hu : x ∈ U) :
    ∃ y ∈ Q.carrier, y ∈ U ∧ f (N y) ≠ c := by
  by_cases he : f (N x) = c
  · have aux : ∃ p ∈ Q.carrier, f (N p) ≠ c := by
      have ho : Q.o ∈ Q.carrier := by simp [Cell.carrier,fun k => (Q.pos k).le]
      by_cases h0 : f (N Q.o) = c
      · obtain ⟨d,hd'⟩ := hne
        let v := Q.back N hd hg (d-N Q.o)
        have hr := Q.ray ho (Q.back_mem N hd hg (d-N Q.o)) (by
          intro k hk
          simp [Cell.active,(Q.pos k).ne] at hk)
        obtain ⟨r,hr',hp⟩ := (hr.and (show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r from
          self_mem_nhdsWithin)).exists
        refine ⟨_,hr',?_⟩
        rw [map_add,map_smul,Cell.forward_back,map_add,map_smul,map_sub,h0]
        simpa using mul_ne_zero hp.ne' (sub_ne_zero.mpr hd')
      · exact ⟨Q.o,ho,h0⟩
    obtain ⟨p,hp,hn⟩ := aux
    have hv : p-x ∈ Q.S := by
      simpa using Q.S.sub_mem hp.1 hx.1
    have hr := Q.ray hx hv (by
      intro k hk
      rw [show p-x = (p-Q.o)-(x-Q.o) by abel,map_sub,show Q.a k (x-Q.o) = _ from hk]
      exact sub_nonpos.mpr (hp.2 k))
    have hc : Continuous (fun r : ℝ => x + r • (p-x)) := by fun_prop
    have hh := (hc.continuousWithinAt (s := Ioi 0) (x := 0)).eventually
      (hU.eventually_mem (by simpa using hu))
    obtain ⟨r,hr',hrU,hrp⟩ := (hr.and (hh.and (show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r from
      self_mem_nhdsWithin))).exists
    refine ⟨_,hr',hrU,?_⟩
    rw [map_add,map_smul,map_sub,map_add,map_smul,map_sub,he]
    simpa using mul_ne_zero hrp.ne' (sub_ne_zero.mpr hn)
  · exact ⟨x,hx,hu,he⟩

theorem avoid_all {J : Type} [Finite J] (Q : Cell E)
    (hd : Q.Pure (F := F)) (hg : Q.Good N)
    (f : J → F →L[ℝ] ℝ) (c : J → ℝ) (hne : ∀ j, ∃ d, f j d ≠ c j)
    {U : Set E} (hU : IsOpen U) {x : E} (hx : x ∈ Q.carrier) (hu : x ∈ U) :
    ∃ y ∈ Q.carrier, y ∈ U ∧ ∀ j, f j (N y) ≠ c j := by
  classical
  let _ := Fintype.ofFinite J
  suffices ha : ∀ s : Finset J, ∀ V : Set E, IsOpen V →
      ∀ z ∈ Q.carrier, z ∈ V → ∃ y ∈ Q.carrier, y ∈ V ∧ ∀ j ∈ s, f j (N y) ≠ c j by
    simpa using ha Finset.univ U hU x hx hu
  intro s
  induction s using Finset.induction_on with
  | empty => exact fun _ _ z hz hv => ⟨z,hz,hv,by simp⟩
  | @insert j s _ ih =>
    intro V hv z hz hzv
    obtain ⟨y,hy,hyv,hyj⟩ := avoid_one N Q hd hg (f j) (c j) (hne j) hv hz hzv
    have ho : IsOpen {p | f j (N p) ≠ c j} :=
      (isClosed_eq ((f j).continuous.comp N.continuous) continuous_const).isOpen_compl
    obtain ⟨w,hw,⟨hwv,hwj⟩,hws⟩ := ih _ (hv.inter ho) y hy ⟨hyv,hyj⟩
    exact ⟨w,hw,hwv,by rw [Finset.forall_mem_insert]; exact ⟨hwj,hws⟩⟩


/-- The displacement theorem of the paper, with the operator bound
as parameter. Starts at corners are recovered by a closed-set argument. -/
theorem displacement [Finite I] (dim : PureDim (F := F) P) (bal : Balanced P)
    {C : ℝ} (bound : Bound P N C) {z : E} (hz : z ∈ retained P N) (h : F) :
    Reach P N C z h := by
  classical
  let J := Σ i : {i // (P i).Good N},
    {p : Fin (P i.val).m × Fin (P i.val).m // p.2 ≠ p.1}
  have aux := fun j : J => obstruction N (P j.1.val) (dim j.1.val) j.1.property h
    j.2.val.1 j.2.val.2 j.2.property
  choose f c hfc using aux
  by_contra hf
  have hop : IsOpen {x | Reach P N C x h}ᶜ :=
    (reach_closed P N dim C continuous_id continuous_const).isOpen_compl
  obtain ⟨i,hi,hzi⟩ := hz
  obtain ⟨y,hy,hn,ha⟩ := avoid_all N (P i) (dim i) hi f c
    (fun j => (hfc j).1) hop hzi hf
  apply hn
  apply regular_reach P N dim bal bound ⟨i,hi,hy⟩
  intro r hr t x hx he k l hk hl
  by_contra hne
  let j : J := ⟨⟨r,hr⟩,⟨(k,l),hne⟩⟩
  exact ha j ((hfc j).2 _ t x hx he hk hl)

/-- The maximum taken over the retained cells only, with floor one. -/
theorem optimal_bound [Finite I] (dim : PureDim (F := F) P) :
    ∃ C : ℝ, 1 ≤ C ∧ Bound P N C ∧
      ∀ D : ℝ, 1 ≤ D → Bound P N D → C ≤ D := by
  classical
  let J := {i // (P i).Good N}
  let _ := Fintype.ofFinite J
  let f : Option J → ℝ
    | none => 1
    | some i => ‖(P i.val).back N (dim i.val) i.property‖
  let C := Finset.univ.sup' (Finset.univ_nonempty (α := Option J)) f
  have h : ∀ j, f j ≤ C := fun j => Finset.le_sup' f (Finset.mem_univ j)
  refine ⟨C,h none,?_,?_⟩
  · intro i hi v hv
    have ht := ((P i).back N (dim i) hi).le_opNorm (N v)
    rw [(P i).back_forward N (dim i) hi hv] at ht
    exact ht.trans (mul_le_mul_of_nonneg_right (h (some ⟨i,hi⟩)) (norm_nonneg _))
  · intro D hD hb
    apply Finset.sup'_le
    rintro (_|i) _
    · exact hD
    · apply ContinuousLinearMap.opNorm_le_bound _ (zero_le_one.trans hD)
      intro v
      have hv := hb _ i.property _ ((P i.val).back_mem N (dim i.val) i.property v)
      rwa [Cell.forward_back] at hv

def scale (s : ℝ) (G : Set E) := (fun x => s • x) '' G

omit [FiniteDimensional ℝ E] in
theorem scale_closed {G : Set E} (hG : IsClosed G) {s : ℝ} (hs : 0 < s) :
    IsClosed (scale s G) := by
  have eq : scale s G = (fun x => s⁻¹ • x) ⁻¹' G := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      simpa [inv_smul_smul₀ hs.ne'] using hy
    · intro hx
      exact ⟨s⁻¹ • x,hx,smul_inv_smul₀ hs.ne' _⟩
  rw [eq]
  exact hG.preimage (by fun_prop)

theorem displacement_dilated [Finite I] (dim : PureDim (F := F) P) (bal : Balanced P)
    {C : ℝ} (bound : Bound P N C) {s : ℝ} (hs : 0 < s)
    {z : E} (hz : z ∈ scale s (retained P N)) (h : F) :
    ∃ y ∈ scale s (retained P N), N (y-z) = h ∧ ‖y-z‖ ≤ C * ‖h‖ := by
  obtain ⟨x,hx,rfl⟩ := hz
  obtain ⟨y,hy,he,hd⟩ := displacement P N dim bal bound hx (s⁻¹ • h)
  refine ⟨s • y,⟨y,hy,rfl⟩,?_,?_⟩
  · rw [← smul_sub,map_smul,he,smul_inv_smul₀ hs.ne']
  · rw [← smul_sub,norm_smul]
    apply (mul_le_mul_of_nonneg_left hd (norm_nonneg s)).trans
    rw [mul_left_comm,← norm_smul,smul_inv_smul₀ hs.ne']
end EAC.Tropical
end

/- Correction -/
noncomputable section
open Set Filter Topology Metric
namespace EAC.Tropical

variable {E F I : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ E]

/-- Nonlinear correction by minimizing the residual on the compact set of
points still within budget, including the remaining correction cost. -/
theorem correct_zero (N : E →L[ℝ] F) {G : Set E} (hG : IsClosed G)
    {C : ℝ} (hC : 0 < C)
    (lift : ∀ x ∈ G, ∀ u, ∃ y ∈ G, N (y-x) = u ∧ ‖y-x‖ ≤ C * ‖u‖)
    (p : E → F) {z : E} (hz : z ∈ G)
    (diff : ∀ x ∈ closedBall z (2*C*‖p z‖), DifferentiableAt ℝ p x)
    (err : ∀ x ∈ closedBall z (2*C*‖p z‖), ‖fderiv ℝ p x - N‖ ≤ 1/(2*C)) :
    ∃ y ∈ G, ‖y-z‖ ≤ 2*C*‖p z‖ ∧ p y = 0 := by
  let R := 2*C*‖p z‖
  let B := closedBall z R
  let K := (fun x => ‖x-z‖ + 2*C*‖p x‖) ⁻¹' Iic R ∩ B ∩ G
  have cp : ContinuousOn p B := fun x hx => (diff x hx).continuousAt.continuousWithinAt
  have hK : IsCompact K := by
    have hc : ContinuousOn (fun x => ‖x-z‖ + 2*C*‖p x‖) B :=
      (continuous_id.sub continuous_const).norm.continuousOn.add
        (continuousOn_const.mul cp.norm)
    obtain ⟨u,hu,he⟩ := continuousOn_iff_isClosed.mp hc (Iic R) isClosed_Iic
    unfold K
    rw [he,inter_comm u]
    exact ((isCompact_closedBall z R).inter_right hu).inter_right hG
  have hR : 0 ≤ R := by unfold R; positivity
  have hzK : z ∈ K := ⟨⟨by change ‖z-z‖ + 2*C*‖p z‖ ≤ R; simp [R],
      mem_closedBall_self hR⟩,hz⟩
  obtain ⟨x,⟨⟨hx,hxb⟩,hxg⟩,hmin⟩ := hK.exists_isMinOn ⟨z,hzK⟩
    (cp.norm.mono fun _ h => h.1.2)
  change ‖x-z‖ + 2*C*‖p x‖ ≤ R at hx
  refine ⟨x,hxg,by simpa [dist_eq_norm] using (mem_closedBall.mp hxb),?_⟩
  obtain ⟨y,hyg,hn,hd⟩ := lift x hxg (-p x)
  rw [norm_neg] at hd
  have ht : ‖y-z‖ ≤ ‖y-x‖ + ‖x-z‖ := by
    simpa only [dist_eq_norm] using dist_triangle y x z
  have hyb : y ∈ B := by
    rw [show B = closedBall z R from rfl,mem_closedBall,dist_eq_norm]
    linarith [norm_nonneg (y-x)]
  have he := Convex.norm_image_sub_le_of_norm_fderiv_le' diff err
    (convex_closedBall z R) hxb hyb
  rw [hn,sub_neg_eq_add,sub_add_cancel] at he
  have half : ‖p y‖ ≤ ‖p x‖ / 2 := by
    apply he.trans
    apply (mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ 1/(2*C))).trans
    exact le_of_eq (by field_simp)
  have hyK : y ∈ K := by
    refine ⟨⟨?_,hyb⟩,hyg⟩
    change ‖y-z‖ + 2*C*‖p y‖ ≤ R
    linarith [mul_le_mul_of_nonneg_left half hC.le]
  have le : ‖p x‖ ≤ ‖p y‖ := hmin hyK
  exact norm_eq_zero.mp (by linarith [norm_nonneg (p x)])

variable [FiniteDimensional ℝ F]

/-- The correction on every positive dilation, with the same inverse bound. -/
theorem fan_zero [Finite I] (P : I → Cell E) (N : E →L[ℝ] F)
    (dim : PureDim (F := F) P) (bal : Balanced P)
    {C : ℝ} (hC : 0 < C) (bound : Bound P N C) {s : ℝ} (hs : 0 < s)
    (p : E → F) {z : E} (hz : z ∈ scale s (retained P N))
    (diff : ∀ x ∈ closedBall z (2*C*‖p z‖), DifferentiableAt ℝ p x)
    (err : ∀ x ∈ closedBall z (2*C*‖p z‖), ‖fderiv ℝ p x - N‖ ≤ 1/(2*C)) :
    ∃ y ∈ scale s (retained P N), ‖y-z‖ ≤ 2*C*‖p z‖ ∧ p y = 0 :=
  correct_zero N (scale_closed (closed_retained P N) hs) hC
    (fun _ hx => displacement_dilated P N dim bal bound hs hx) p hz diff err
end EAC.Tropical
end

/- Hoffman -/
noncomputable section
open Set Filter Topology Metric
namespace EAC.Tropical

variable {E F I : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def polyhedron (a : I → E →L[ℝ] ℝ) (b : I → ℝ) := {x | ∀ i, a i x ≤ b i}
def cone (a : I → E →L[ℝ] ℝ) (J : Set I) := {v | ∀ i ∈ J, a i v ≤ 0}

variable (a : I → E →L[ℝ] ℝ) (b : I → ℝ) (A : E →L[ℝ] F)

theorem closed_polyhedron : IsClosed (polyhedron a b) := by
  have he : polyhedron a b = ⋂ i, {x | a i x ≤ b i} := by
    ext; simp [polyhedron]
  rw [he]
  exact isClosed_iInter fun i => isClosed_le (a i).continuous continuous_const

theorem step_cone [Finite I] {x w : E} (hx : x ∈ polyhedron a b)
    (hw : w ∈ cone a {i | a i x = b i}) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, x + r • w ∈ polyhedron a b := by
  change ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ i, a i (x+r • w) ≤ b i
  rw [Filter.eventually_all]
  intro i
  rcases (hx i).lt_or_eq with h | h
  · have hc : Continuous (fun r : ℝ => a i (x+r • w)) := by fun_prop
    exact (hc.continuousWithinAt.tendsto.eventually_lt tendsto_const_nhds
      (by simpa using h : a i (x+(0:ℝ) • w) < b i)).mono fun _ ht => ht.le
  · filter_upwards [self_mem_nhdsWithin] with r hr
    rw [map_add,map_smul,smul_eq_mul,h]
    exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos
      (le_of_lt (show 0 < r from hr)) (hw i h))

/-- Nearest-point inequality extended from small steps to the entire cone.
This works without a Euclidean norm. -/
theorem nearest_cone [Finite I] {x y : E} (hy : y ∈ polyhedron a b)
    (hmin : ∀ z ∈ polyhedron a b, A z = A y → ‖x-y‖ ≤ ‖x-z‖)
    {w : E} (hw : w ∈ cone a {i | a i y = b i}) (ha : A w = 0) :
    ‖x-y‖ ≤ ‖x-y-w‖ := by
  have hlt : ∀ᶠ r : ℝ in 𝓝[>] 0, r < 1 :=
    (eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
  obtain ⟨r,hr,hl,hp⟩ := ((step_cone a b hy hw).and (hlt.and
    (show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r from self_mem_nhdsWithin))).exists
  have hm := hmin _ hr (by rw [map_add,map_smul,ha,smul_zero,add_zero])
  rw [show x-(y+r • w) = (1-r) • (x-y) + r • (x-y-w) by
    rw [sub_smul,one_smul,smul_sub r (x-y) w]; abel] at hm
  have he := hm.trans (norm_add_le _ _)
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hl.le),norm_smul,
    Real.norm_eq_abs,abs_of_pos hp] at he
  apply le_of_mul_le_mul_left _ hp
  linarith

def admissible (J : Set I) :=
  {v : E | v ∈ cone a J ∧ ∀ w ∈ cone a J, A w = 0 → ‖v‖ ≤ ‖v-w‖}

theorem closed_admissible (J : Set I) : IsClosed (admissible a A J) := by
  have h1 : cone a J = ⋂ i : J, {v | a i.val v ≤ 0} := by ext; simp [cone]
  let W := {w // w ∈ cone a J ∧ A w = 0}
  have h2 : admissible a A J = cone a J ∩ ⋂ w : W, {v | ‖v‖ ≤ ‖v-w.val‖} := by
    ext v
    simp [admissible,W]
  rw [h2]
  apply IsClosed.inter
  · rw [h1]
    exact isClosed_iInter fun _ => isClosed_le (by fun_prop) continuous_const
  · exact isClosed_iInter fun w : W => isClosed_le continuous_id.norm
      (continuous_id.sub (continuous_const (y := w.val))).norm

theorem unit_admissible [Finite I] {x y : E} (hx : x ∈ polyhedron a b)
    (hy : y ∈ polyhedron a b) (hne : x ≠ y)
    (hmin : ∀ z ∈ polyhedron a b, A z = A y → ‖x-y‖ ≤ ‖x-z‖) :
    ‖x-y‖⁻¹ • (x-y) ∈ admissible a A {i | a i y = b i} := by
  have hn : 0 < ‖x-y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  constructor
  · intro i hi
    rw [map_smul,map_sub,smul_eq_mul,show a i y = _ from hi]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr (hx i))
  · intro w hw ha
    have hw' : ‖x-y‖ • w ∈ cone a {i | a i y = b i} := by
      intro i hi
      rw [map_smul,smul_eq_mul]
      exact mul_nonpos_of_nonneg_of_nonpos hn.le (hw i hi)
    have hm := nearest_cone a b A hy hmin hw' (by rw [map_smul,ha,smul_zero])
    have hr := mul_le_mul_of_nonneg_left hm (inv_nonneg.mpr hn.le)
    simpa only [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn),smul_sub,
      inv_smul_smul₀ hn.ne'] using
        (show ‖‖x-y‖⁻¹ • (x-y)‖ ≤ ‖‖x-y‖⁻¹ • (x-y - ‖x-y‖ • w)‖ from by
          rwa [norm_smul,norm_smul ‖x-y‖⁻¹,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn)])


variable [FiniteDimensional ℝ E]

/-- A uniform constant across all fibers. The active rows take only
finitely many values, and the normalized admissible vectors avoid ker A. -/
theorem uniform_fiber [Finite I] :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ polyhedron a b, ∀ y ∈ polyhedron a b,
      (∀ z ∈ polyhedron a b, A z = A y → ‖x-y‖ ≤ ‖x-z‖) →
      ‖x-y‖ ≤ C * ‖A x-A y‖ := by
  classical
  let S := sphere (0:E) 1 ∩ ⋃ J : Set I, admissible a A J
  have hS : IsCompact S := (isCompact_sphere _ _).inter_right
    (isClosed_iUnion_of_finite (closed_admissible a A))
  have aux : ∃ C : ℝ, 0 < C ∧ ∀ u ∈ S, 1 ≤ C * ‖A u‖ := by
    by_cases hs : S.Nonempty
    · obtain ⟨u,⟨hu,hu'⟩,hm⟩ := hS.exists_isMinOn hs A.continuous.norm.continuousOn
      obtain ⟨J,hj⟩ := mem_iUnion.mp hu'
      have hn : ‖u‖ = 1 := by simpa [mem_sphere] using hu
      have ha : 0 < ‖A u‖ := by
        apply norm_pos_iff.mpr
        intro hz
        have h := hj.2 u hj.1 hz
        simp [hn] at h
        exact (not_le.mpr zero_lt_one) h
      refine ⟨‖A u‖⁻¹,inv_pos.mpr ha,fun v hv => ?_⟩
      have ht : ‖A u‖ ≤ ‖A v‖ := hm hv
      simpa [ha.ne'] using mul_le_mul_of_nonneg_left ht (inv_pos.mpr ha).le
    · exact ⟨1,zero_lt_one,fun u hu => False.elim (hs ⟨u,hu⟩)⟩
  obtain ⟨C,hC,h⟩ := aux
  refine ⟨C,hC,?_⟩
  intro x hx y hy hm
  by_cases hxy : x = y
  · simp [hxy]
  have hn : 0 < ‖x-y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hu : ‖x-y‖⁻¹ • (x-y) ∈ S := by
    refine ⟨?_,mem_iUnion.mpr ⟨_,unit_admissible a b A hx hy hxy hm⟩⟩
    rw [mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn),
      inv_mul_cancel₀ hn.ne']
  have he := h _ hu
  rw [map_smul,map_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn),
    mul_left_comm,← div_eq_inv_mul] at he
  simpa only [one_mul] using (le_div_iff₀ hn).mp he

/-- A nearest representative in any specified nonempty fiber. -/
theorem nearest_fiber {z : E} (hz : z ∈ polyhedron a b) (x : E) :
    ∃ y ∈ polyhedron a b, A y = A z ∧
      ∀ w ∈ polyhedron a b, A w = A y → ‖x-y‖ ≤ ‖x-w‖ := by
  let K := closedBall x ‖x-z‖ ∩ (polyhedron a b ∩ {u | A u = A z})
  have hK : IsCompact K := (isCompact_closedBall _ _).inter_right
    ((closed_polyhedron a b).inter (isClosed_eq A.continuous continuous_const))
  have hzK : z ∈ K := ⟨by rw [mem_closedBall,dist_comm,dist_eq_norm],hz,rfl⟩
  have hc : Continuous fun y => ‖x-y‖ := by fun_prop
  obtain ⟨y,⟨_,hy,he⟩,hm⟩ := hK.exists_isMinOn ⟨z,hzK⟩ hc.continuousOn
  refine ⟨y,hy,he,?_⟩
  intro w hw hw'
  rcases le_total ‖x-z‖ ‖x-w‖ with h | h
  · exact le_trans (hm hzK) h
  · exact hm (show w ∈ K from ⟨by rwa [mem_closedBall,dist_comm,dist_eq_norm],hw,hw'.trans he⟩)

/-- Hoffman correction, including attainment when feasibility is given
only by arbitrarily small residuals. No closed-image premise. -/
theorem hoffman [Finite I] (d : F)
    (approx : ∀ ε : ℝ, 0 < ε → ∃ x ∈ polyhedron a b, ‖A x-d‖ ≤ ε) :
    (∃ y ∈ polyhedron a b, A y = d) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ x ∈ polyhedron a b,
        ∃ y ∈ polyhedron a b, A y = d ∧ ‖x-y‖ ≤ C * ‖A x-d‖ := by
  obtain ⟨C,hC,h⟩ := uniform_fiber a b A
  obtain ⟨x,hx,_⟩ := approx 1 zero_lt_one
  let R := C * (‖A x-d‖+1)
  let K := closedBall x R ∩ polyhedron a b
  have hc : IsCompact K := (isCompact_closedBall _ _).inter_right (closed_polyhedron a b)
  have hxK : x ∈ K := ⟨mem_closedBall_self (by unfold R; positivity),hx⟩
  have hp : Continuous fun u => ‖A u-d‖ := by fun_prop
  obtain ⟨u,hu,hm⟩ := hc.exists_isMinOn ⟨x,hxK⟩ hp.continuousOn
  have he : A u = d := by
    by_contra hne
    have hn : 0 < ‖A u-d‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    obtain ⟨z,hz,hz'⟩ := approx (min 1 (‖A u-d‖/2)) (by positivity)
    obtain ⟨y,hy,hey,hmy⟩ := nearest_fiber a b A hz x
    have hd := h x hx y hy hmy
    rw [hey] at hd
    have hyK : y ∈ K := by
      refine ⟨?_,hy⟩
      rw [mem_closedBall,dist_comm,dist_eq_norm]
      apply hd.trans
      apply mul_le_mul_of_nonneg_left _ hC.le
      have ht := dist_triangle (A x) d (A z)
      simp only [dist_eq_norm] at ht
      rw [norm_sub_rev d] at ht
      exact ht.trans (add_le_add le_rfl (hz'.trans (min_le_left _ _)))
    have ht : ‖A u-d‖ ≤ ‖A y-d‖ := hm hyK
    rw [hey] at ht
    linarith [hz'.trans (min_le_right _ _)]
  refine ⟨⟨u,hu.2,he⟩,C,hC,?_⟩
  intro v hv
  obtain ⟨y,hy,hey,hmy⟩ := nearest_fiber a b A hu.2 v
  refine ⟨y,hy,hey.trans he,?_⟩
  simpa only [hey,he] using h v hv y hy hmy
end EAC.Tropical
end

/- Levels -/
noncomputable section
open Set Filter Topology Metric
namespace EAC.Tropical

variable {E F I J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ E]
  [FiniteDimensional ℝ F]
variable (P : I → Cell E) (N : E →L[ℝ] F)

/-- A relatively open patch covered by finitely many equal-dimensional cells
has a covering cell of the same span through every point of the patch. -/
theorem same_span [Finite I] (B : Submodule ℝ E)
    (hd : ∀ i, Module.finrank ℝ B = Module.finrank ℝ (P i).S)
    (x : E) {U : Set E} (ho : IsOpen U) (hx : x ∈ U)
    (cover : ∀ y ∈ U, y-x ∈ B → ∃ i, y ∈ (P i).carrier) :
    ∃ i, (P i).S = B ∧ x ∈ (P i).carrier := by
  classical
  let _ := Fintype.ofFinite I
  by_contra! hn
  suffices ha : ∀ s : Finset I, ∀ V : Set E, IsOpen V → ∀ p ∈ V, p-x ∈ B →
      ∃ q ∈ V, q-x ∈ B ∧ ∀ i ∈ s, (P i).S ≠ B → q ∉ (P i).carrier by
    let T := ⋃ i : {i // (P i).S = B}, (P i.val).carrier
    have ht : IsClosed T := isClosed_iUnion_of_finite (fun i => (P i.val).closed)
    have hxt : x ∉ T := fun h => by
      obtain ⟨i,hi⟩ := mem_iUnion.mp h
      exact hn _ i.property hi
    obtain ⟨q,⟨hq,hqt⟩,hb,hq'⟩ := ha Finset.univ _ (ho.inter ht.isOpen_compl) x
      ⟨hx,hxt⟩ (by simp)
    obtain ⟨i,hi⟩ := cover q hq hb
    exact hq' i (Finset.mem_univ _) (fun h => hqt (mem_iUnion.mpr ⟨⟨i,h⟩,hi⟩)) hi
  intro s
  induction s using Finset.induction_on with
  | empty => exact fun _ _ p hp hb => ⟨p,hp,hb,by simp⟩
  | @insert i s _ ih =>
    intro V hv p hp hb
    by_cases he : (P i).S = B
    · obtain ⟨q,hq,hbq,hqs⟩ := ih V hv p hp hb
      exact ⟨q,hq,hbq,by rw [Finset.forall_mem_insert]; exact ⟨fun h => (h he).elim,hqs⟩⟩
    have aux : ∃ q ∈ V, q-x ∈ B ∧ q ∉ (P i).carrier := by
      by_cases h : p ∈ (P i).carrier
      · have hle : ¬ B ≤ (P i).S :=
          fun ht => he (Submodule.eq_of_le_of_finrank_eq ht (hd i)).symm
        have ht : ∃ v ∈ B, v ∉ (P i).S := by
          by_contra! hf
          exact hle (fun _ h' => hf _ h')
        obtain ⟨v,hv',hnot⟩ := ht
        have hc : Continuous (fun r : ℝ => p+r • v) := by fun_prop
        have hr := (hc.continuousWithinAt (s := Ioi 0) (x := 0)).eventually
          (hv.eventually_mem (by simpa using hp))
        obtain ⟨r,hr',hrp⟩ := (hr.and (show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r from
          self_mem_nhdsWithin)).exists
        refine ⟨p+r • v,hr',by rw [add_sub_right_comm]; exact B.add_mem hb (B.smul_mem _ hv'),?_⟩
        intro hm
        have hrm := (P i).S.sub_mem hm.1 h.1
        rw [add_sub_right_comm,add_sub_cancel_left] at hrm
        have hvv := (P i).S.smul_mem r⁻¹ hrm
        rw [inv_smul_smul₀ hrp.ne'] at hvv
        exact hnot hvv
      · exact ⟨p,hp,hb,h⟩
    obtain ⟨q,hq,hqb,hqn⟩ := aux
    obtain ⟨w,⟨hw,hi⟩,hw',hs⟩ := ih _ (hv.inter (P i).closed.isOpen_compl) q ⟨hq,hqn⟩ hqb
    exact ⟨w,hw,hw',by rw [Finset.forall_mem_insert]; exact ⟨fun _ => hi,hs⟩⟩

omit [FiniteDimensional ℝ F] in
/-- Start from a fixed valued initial with a common transverse span B.
The strict gaps are precisely the scores of the positions outside the
trivial minimizing lists relative to their chosen surviving positions. -/
theorem translated_ray [Finite I] [Finite J]
    (dim : PureDim (F := F) P) (B : Submodule ℝ E)
    (hb : Module.finrank ℝ B = Module.finrank ℝ F)
    (hn : ∀ v ∈ B, N v = 0 → v = 0) (v₀ r w : E) (hr : r ∈ B) (hw : w ∈ B)
    (a : J → E →L[ℝ] ℝ) (b : J → ℝ) (ray : ∀ j, 0 ≤ a j r)
    (inside : ∀ j, 0 < a j w)
    (cover : ∀ u ∈ B, (∀ j, b j < a j u) → ∃ i, v₀+u ∈ (P i).carrier) :
    ∃ v : E, ∀ c : ℝ, 0 ≤ c → v+c • r ∈ retained P N := by
  have he : ∀ᶠ L : ℝ in atTop, ∀ j, b j / a j w < L := by
    rw [Filter.eventually_all]
    exact fun j => eventually_gt_atTop _
  obtain ⟨L,hL⟩ := he.exists
  refine ⟨v₀+L • w,?_⟩
  intro c hc
  let x := v₀+L • w+c • r
  let U := ⋂ j, {p | b j < a j (p-v₀)}
  have hu : IsOpen U := isOpen_iInter_of_finite fun j =>
    isOpen_lt continuous_const (by fun_prop)
  have hxu : x ∈ U := by
    apply mem_iInter.mpr
    intro j
    change b j < a j (v₀+L • w+c • r-v₀)
    rw [add_assoc,add_sub_cancel_left,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    exact lt_add_of_lt_of_nonneg ((div_lt_iff₀ (inside j)).mp (hL j))
      (mul_nonneg hc (ray j))
  have hxb : x-v₀ ∈ B := by
    unfold x
    rw [add_assoc,add_sub_cancel_left]
    exact B.add_mem (B.smul_mem _ hw) (B.smul_mem _ hr)
  have hh : ∀ y ∈ U, y-x ∈ B → ∃ i, y ∈ (P i).carrier := by
    intro y hy hy'
    have ht : y-v₀ ∈ B := by simpa using B.add_mem hy' hxb
    simpa using cover (y-v₀) ht (fun j => mem_iInter.mp hy j)
  obtain ⟨i,hi,hxi⟩ := same_span P B (fun j => hb.trans (dim j).symm) x hu hxu hh
  exact ⟨i,fun v hv => hn v (hi ▸ hv),hxi⟩

/-- Explicit bound at the actual nonlinear level. The two additive errors
are the starting logarithmic displacement and the residual at the center. -/
theorem nonlinear_level [Finite I] (dim : PureDim (F := F) P) (bal : Balanced P)
    {C : ℝ} (hC : 0 < C) (bound : Bound P N C) (r v : E)
    (ray : ∀ c : ℝ, 0 ≤ c → v+c • r ∈ retained P N)
    (p : E → F) {A l D R : ℝ} (ha : 0 ≤ A) (hl : 0 < l)
    (center : ‖p (A • r)‖ ≤ D)
    (budget : l*‖v‖ + 2*C*(D + (‖N‖ + 1/(2*C))*(l*‖v‖)) ≤ R)
    (diff : ∀ x ∈ closedBall (A • r) R, DifferentiableAt ℝ p x)
    (err : ∀ x ∈ closedBall (A • r) R, ‖fderiv ℝ p x - N‖ ≤ 1/(2*C)) :
    ∃ y ∈ scale l (retained P N), ‖y-A • r‖ ≤ R ∧ p y = 0 := by
  let x := A • r
  let z := l • (v+(A/l) • r)
  have hz : z ∈ scale l (retained P N) := ⟨_,ray _ (div_nonneg ha hl.le),rfl⟩
  have hd : ‖z-x‖ = l*‖v‖ := by
    unfold z x
    rw [smul_add,smul_smul,mul_div_cancel₀ _ hl.ne',add_sub_cancel_right,norm_smul,
      Real.norm_eq_abs,abs_of_pos hl]
  have hD := (norm_nonneg _).trans center
  have hsmall : l*‖v‖ ≤ R := le_trans (le_add_of_nonneg_right (by positivity)) budget
  have hx : x ∈ closedBall x R := mem_closedBall_self ((by positivity : 0 ≤ l*‖v‖).trans hsmall)
  have hzb : z ∈ closedBall x R := by rwa [mem_closedBall,dist_eq_norm,hd]
  have ht := Convex.norm_image_sub_le_of_norm_fderiv_le' diff err
    (convex_closedBall x R) hx hzb
  have hres : ‖p z‖ ≤ D + (‖N‖ + 1/(2*C))*(l*‖v‖) := by
    have h1 := dist_triangle (p z) (p x + N (z-x)) (0:F)
    simp only [dist_eq_norm] at h1
    rw [sub_zero,sub_zero,← sub_sub] at h1
    have h2 := norm_add_le (p x) (N (z-x))
    have h3 := N.le_opNorm (z-x)
    change ‖p x‖ ≤ D at center
    rw [hd] at ht h3
    linarith
  have hb : closedBall z (2*C*‖p z‖) ⊆ closedBall x R := by
    intro y hy
    rw [mem_closedBall] at hy ⊢
    apply (dist_triangle y z x).trans
    rw [dist_eq_norm z x,hd,add_comm]
    exact le_trans (add_le_add le_rfl
      (hy.trans (mul_le_mul_of_nonneg_left hres (by positivity)))) budget
  obtain ⟨y,hyg,hy,hpy⟩ := fan_zero P N dim bal hC bound hl p hz
    (fun u hu => diff u (hb hu)) (fun u hu => err u (hb hu))
  exact ⟨y,hyg,by rw [← dist_eq_norm]; exact hb (by rwa [mem_closedBall,dist_eq_norm]),hpy⟩
end EAC.Tropical
end

/- Projection -/
noncomputable section
namespace EAC
variable {n k r : ℕ} {V : Set (Point n)} {A : Rows k n}

/-- A finite list of nonzero tests can be avoided simultaneously. -/
theorem avoid_finite {ι : Type} (h : Irred V)
    (f : ι → (Coord n → ℂ) → ℂ) (hf : ∀ i, Poly (f i))
    (hn : ∀ i, ∃ p ∈ V, f i (coords p) ≠ 0) (s : Finset ι) :
    ∃ p ∈ V, ∀ i ∈ s, f i (coords p) ≠ 0 := by
  classical
  suffices aux : ∃ g, Poly g ∧ (∃ p ∈ V, g (coords p) ≠ 0) ∧
      ∀ p ∈ V, g (coords p) ≠ 0 → ∀ i ∈ s, f i (coords p) ≠ 0 by
    obtain ⟨g,_,⟨p,hp,he⟩,hh⟩ := aux
    exact ⟨p,hp,hh p hp he⟩
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨p,hp⟩ := h.1
    exact ⟨_,Poly.c 1,⟨p,hp,one_ne_zero⟩,by simp⟩
  | @insert i s _ ih =>
    obtain ⟨g,hg,⟨p,hp,he⟩,hh⟩ := ih
    refine ⟨_,hg.mul (hf i),?_,?_⟩
    · by_contra! hzero
      obtain ⟨q,hq,hne⟩ := hn i
      exact (h.2 _ _ hg (hf i) hzero).elim (fun h' => he (h' p hp))
        (fun h' => hne (h' q hq))
    · intro q hq hm
      rw [Finset.forall_mem_insert]
      exact ⟨right_ne_zero_of_mul hm,hh q hq (left_ne_zero_of_mul hm)⟩

theorem infinite_coordinate (h : Irred V) (hf : Free V) (i : Fin n) :
    ((fun p : Point n => p.1 i) '' V).Infinite := by
  classical
  let a : Row n := fun j => if i = j then 1 else 0
  have ha : a ≠ 0 := by
    intro h0
    simpa [a] using congrFun h0 i
  intro hfin
  let f := fun (c : ℂ) (x : Coord n → ℂ) => x (.inl i) - c
  have hn : ∀ c, ∃ p ∈ V, f c (coords p) ≠ 0 := by
    intro c
    obtain ⟨p,hp,he⟩ := (hf a ha c).1
    exact ⟨p,hp,sub_ne_zero.mpr (by simpa [lin,a,coords] using he)⟩
  obtain ⟨p,hp,hp'⟩ := avoid_finite h f (fun c => (Poly.x _).sub (Poly.c c)) hn hfin.toFinset
  exact hp' (p.1 i) (hfin.mem_toFinset.mpr ⟨p,hp,rfl⟩) (sub_self _)

/-- Discharges GeometryInput.positive for every coordinate count. -/
theorem positive_dimension (hn : 0 < n) (hv : Hyp V) : AtLeast V Prod.fst 1 := by
  let i : Fin n := ⟨0,hn⟩
  refine ⟨⟨fun _ => i,fun _ _ _ => Subsingleton.elim _ _⟩,?_⟩
  intro f hf hzero t
  have he : ∀ u : ℂ, f (fun _ => u) = 0 :=
    (hf.path (fun u _ => u) (fun _ => UP.x)).ext_on (UP.c 0)
      (infinite_coordinate hv.2.1 hv.2.2.1 i) (by
        rintro _ ⟨p,hp,rfl⟩
        exact hzero p hp)
  rw [show t = fun _ => t 0 by funext j; rw [Subsingleton.elim j 0]]
  exact he _

theorem additive_dichotomy (hn : 0 < n) (hv : Hyp V)
    (hd : ¬ AtLeast V Prod.fst 3) : AddDim V 1 ∨ AddDim V 2 := by
  by_cases h : AtLeast V Prod.fst 2
  · exact Or.inr ⟨h,hd⟩
  · exact Or.inl ⟨positive_dimension hn hv,h⟩

theorem map_into (hv : ClosedG V) (A : Rows k n) {p} (hp : p ∈ V) :
    pairMap A p ∈ imageClosure V A :=
  ⟨mon_torus A (hv.1 _ hp),fun _ _ h => h p hp⟩

theorem image_closed (V : Set (Point n)) (A : Rows k n) : ClosedG (imageClosure V A) := by
  refine ⟨fun _ h => h.1,?_⟩
  intro p ht hp
  exact ⟨ht,fun f hf h => hp f hf fun q hq => hq.2 _ hf h⟩

theorem image_rotund (hv : ClosedG V) (hr : Rotund V) (ha : Indep A) (hk : k ≤ n) :
    Rotund (imageClosure V A) := by
  intro r hp hlt B hb
  have hc : Indep (B*A) := by
    intro x
    obtain ⟨y,hy⟩ := hb x
    obtain ⟨z,hz⟩ := ha y
    exact ⟨z,by rw [add_comp,hz,hy]⟩
  obtain ⟨s,hs⟩ := hr r hp (hlt.trans hk) (B*A) hc
  refine ⟨s,?_⟩
  intro f hf h
  apply hs f hf
  intro p hpm
  change f (fun i => coords (pairMap (B*A) p) (s i)) = 0
  rw [pair_comp B A (hv.1 p hpm)]
  exact h _ (map_into hv A hpm)

theorem image_fold (hv : ClosedG V) (hr : Rotund V) (ha : Tight V A) :
    Fold (imageClosure V A) := by
  obtain ⟨s,hs⟩ := hr k ha.1 ha.2.1.le A ha.2.2.1
  constructor
  · refine ⟨s,?_⟩
    intro f hf h
    exact hs f hf (fun p hp => h _ (map_into hv A hp))
  · rintro ⟨u,hu⟩
    apply ha.2.2.2.2
    refine ⟨u,?_⟩
    intro f hf h
    apply hu f hf
    intro p hp
    exact hp.2 _ (hf.comp (fun x j => x (u j)) (fun _ => Poly.x _)) h


theorem Poly.pow {ι : Type} {f : (ι → ℂ) → ℂ} (h : Poly f) (m : ℕ) :
    Poly (fun p => f p ^ m) := by
  induction m with
  | zero => simpa using Poly.c (ι := ι) 1
  | succ m ih => simpa only [pow_succ] using ih.mul h

theorem Poly.finprod {ι κ : Type} (s : Finset κ) (g : κ → (ι → ℂ) → ℂ)
    (h : ∀ i, Poly (g i)) : Poly (fun p => ∏ i ∈ s, g i p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Poly.c (ι := ι) 1
  | @insert i s hi ih => simpa only [Finset.prod_insert hi] using (h i).mul ih

theorem Poly.finsum {ι κ : Type} (s : Finset κ) (g : κ → (ι → ℂ) → ℂ)
    (h : ∀ i, Poly (g i)) : Poly (fun p => ∑ i ∈ s, g i p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Poly.c (ι := ι) 0
  | @insert i s hi ih => simpa only [Finset.sum_insert hi] using (h i).add ih

/-- Clearing Laurent denominators for arbitrary paired maps. -/
theorem clear_pair (A : Rows k n) {f : (Coord k → ℂ) → ℂ} (hf : Poly f) :
    ∃ g h : (Coord n → ℂ) → ℂ, Poly g ∧ Poly h ∧
      ∀ p : Point n, Torus p.2 → h (coords p) ≠ 0 ∧
        f (coords (pairMap A p)) * h (coords p) = g (coords p) := by
  induction hf with
  | c z => exact ⟨_,_,Poly.c z,Poly.c 1,fun _ _ => ⟨one_ne_zero,mul_one _⟩⟩
  | x j =>
    cases j with
    | inl i =>
      refine ⟨_,_,Poly.finsum Finset.univ
        (fun j (p : Coord n → ℂ) => (A i j : ℂ) * p (.inl j))
        (fun j => (Poly.c _).mul (Poly.x _)),Poly.c 1,?_⟩
      exact fun p _ => ⟨one_ne_zero,mul_one _⟩
    | inr i =>
      let G := fun (a : Row n) (p : Coord n → ℂ) => ∏ j, p (.inr j) ^ (a j).toNat
      have hg : ∀ a, Poly (G a) := fun a => Poly.finprod Finset.univ
        (fun j (p : Coord n → ℂ) => p (.inr j) ^ (a j).toNat)
        (fun j => (Poly.x _).pow _)
      refine ⟨_,_,hg (A i),hg (-A i),?_⟩
      intro p hp
      have hne : G (-A i) (coords p) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr (fun j _ => pow_ne_zero _ (hp j))
      refine ⟨hne,?_⟩
      exact (eq_div_iff hne).mp (chi_parts (A i) (fun _ => p.2) 0 hp)
  | add _ _ ih ij =>
    obtain ⟨g,h,hg,hh,h1⟩ := ih
    obtain ⟨u,v,hu,hv,h2⟩ := ij
    refine ⟨_,_,(hg.mul hv).add (hu.mul hh),hh.mul hv,?_⟩
    intro p hp
    refine ⟨mul_ne_zero (h1 p hp).1 (h2 p hp).1,?_⟩
    rw [← (h1 p hp).2,← (h2 p hp).2]
    ring
  | mul _ _ ih ij =>
    obtain ⟨g,h,hg,hh,h1⟩ := ih
    obtain ⟨u,v,hu,hv,h2⟩ := ij
    refine ⟨_,_,hg.mul hu,hh.mul hv,?_⟩
    intro p hp
    refine ⟨mul_ne_zero (h1 p hp).1 (h2 p hp).1,?_⟩
    rw [← (h1 p hp).2,← (h2 p hp).2]
    ring

theorem image_irred (hv : ClosedG V) (hi : Irred V) (A : Rows k n) :
    Irred (imageClosure V A) := by
  obtain ⟨p,hp⟩ := hi.1
  refine ⟨⟨_,map_into hv A hp⟩,?_⟩
  intro f g hf hg hfg
  obtain ⟨u,s,hu,_,he⟩ := clear_pair A hf
  obtain ⟨v,t,hv',_,he'⟩ := clear_pair A hg
  have h : ∀ p ∈ V, u (coords p) * v (coords p) = 0 := by
    intro q hq
    rw [← (he q (hv.1 q hq)).2,← (he' q (hv.1 q hq)).2,mul_mul_mul_comm,
      hfg _ (map_into hv A hq),zero_mul]
  rcases hi.2 u v hu hv' h with h | h
  · left
    intro q hq
    apply hq.2 f hf
    intro x hx
    obtain ⟨hne,hx'⟩ := he x (hv.1 x hx)
    exact (mul_eq_zero.mp (hx'.trans (h x hx))).resolve_right hne
  · right
    intro q hq
    apply hq.2 g hg
    intro x hx
    obtain ⟨hne,hx'⟩ := he' x (hv.1 x hx)
    exact (mul_eq_zero.mp (hx'.trans (h x hx))).resolve_right hne

theorem image_free (hv : ClosedG V) (hf : Free V) (ha : Sat A) :
    Free (imageClosure V A) := by
  obtain ⟨B,hB⟩ := ha
  intro a hne c
  let D : Rows 1 k := Matrix.of (fun _ j => a j)
  have he : (D*A) 0 ≠ 0 := by
    intro hz
    have hz' : D*A = 0 := by
      ext i j
      rw [Subsingleton.elim i 0]
      exact congrFun hz j
    have hd : D = 0 := by
      calc
        D = D * (A*B) := by rw [hB,Matrix.mul_one]
        _ = 0 := by rw [← Matrix.mul_assoc,hz',Matrix.zero_mul]
    exact hne (congrFun hd 0)
  obtain ⟨⟨p,hp,hp'⟩,⟨q,hq,hq'⟩⟩ := hf _ he c
  refine ⟨⟨_,map_into hv A hp,?_⟩,⟨_,map_into hv A hq,?_⟩⟩
  · exact (congrFun (add_comp D A p.1) 0).symm.trans_ne hp'
  · exact (congrFun (mon_comp D A (hv.1 q hq)) 0).symm.trans_ne hq'

theorem tight_projection (hv : Hyp V) (ha : Tight V A) :
    Hyp (imageClosure V A) ∧ Fold (imageClosure V A) :=
  ⟨⟨image_closed V A,image_irred hv.1 hv.2.1 A,
    image_free hv.1 hv.2.2.1 ha.2.2.2.1,
    image_rotund hv.1 hv.2.2.2 ha.2.2.1 ha.2.1.le⟩,
    image_fold hv.1 hv.2.2.2 ha⟩
end EAC
end
