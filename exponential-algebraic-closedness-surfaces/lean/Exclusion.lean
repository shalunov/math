module
public import Applications
@[expose] public section
noncomputable section
open Set Metric Filter Topology
namespace EAC.ResultI
open MvPolynomial
variable {K X : Type} [Field K] [Algebra ℂ K] [TopologicalSpace X]
    {n : ℕ} {V : Set (Point n)} {R : Point n → Prop}
    {q : (Point n → ℂ) →ₐ[ℂ] K}

namespace FunctionCurve
variable (M : FunctionCurve X (functionField q) (addValue q))

def atGraph (F : fiberRing q) (p : X) := M.value p F (expo (M.point p))


def onScale (F : fiberRing q) (a : X) (m : ℕ) :=
  ∃ i ∈ F.support, ∀ j ∈ F.support, ∃ b : ℂ,
    Leading (fun z => lin (asRow j - asRow i) (M.point (M.u a z))) m b

def simultaneous (F G : fiberRing q) (a : X) (T : ℝ) (s : Finset ℂ) :=
  InjOn (fun w : ℂ => M.point (M.u a w⁻¹)) (s : Set ℂ) ∧
    ∀ w ∈ s, T < ‖w‖ ∧ ‖w‖ < 2*T ∧ M.atGraph F (M.u a w⁻¹) = 0 ∧ M.atGraph G (M.u a w⁻¹) = 0

def mass (F G : fiberRing q) (a : X) :=
  ∃ m : ℕ, 0 < m ∧ M.onScale F a m ∧
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ T : ℝ in atTop, ∃ s : Finset ℂ, M.simultaneous F G a T s ∧ c*T^m ≤ s.card

/-- A zero on the actual exponential section of the generic hypersurface.
The polynomial remains explicit so that a second equation can be tested. -/
theorem end_roots [CompactSpace X] [T1Space X] [ConnectedSpace X]
    (hv : Hyp V) (hq : Generic V q) {F : fiberRing q} (h : F ≠ 0)
    (hz : fiberEval q F = 0) {G : fiberRing q}
    (share : ∀ a, ∀ᶠ p in 𝓝[≠] a, M.atGraph F p = 0 → M.atGraph G p = 0) :
    ∃ a : X, M.mass F G a ∧ ∃ᶠ p in 𝓝[≠] a, M.atGraph F p = 0 := by
  classical
  obtain ⟨i,j,hi,hj,hne⟩ := support_pair hv.1 hq h hz
  let d := Fintype.card F.support
  let e : Fin d ≃ F.support := (Fintype.equivFin F.support).symm
  let k := e.symm ⟨i,hi⟩
  let l := e.symm ⟨j,hj⟩
  let row := fun m => asRow (e m).val - asRow (e k).val
  have hkl : k ≠ l := fun he => hne (congrArg Subtype.val (e.symm.injective he))
  let A : CurveFamily X (Fin d) := {
    toParameters := M.toParameters
    c := fun m => M.ev (F.coeff (e m))
    q := fun m b => lin (row m) (M.point b)
    coeff := fun a m => M.unit a (mem_support_iff.mp (e m).property)
    phase := fun a m => MeromorphicAt.fun_sum (s := Finset.univ)
      (G := fun j z => (row m j : ℂ) * M.point (M.u a z) j)
      fun j _ => (MeromorphicAt.const _ _).mul (M.mer a (addValue q j))
    varies := by
      intro m r hmr
      apply M.toParameters.pole (fun b => lin (row m) (M.point b) - lin (row r) (M.point b))
        (M.moves hq hv.2.2.1 (fun he => hmr (e.injective (Subtype.ext
          (asRow_inj (sub_left_inj.mp he))))))
        |>.imp
      intro a ha h
      exact ha (by rwa [SamePart,sub_zero])
  }
  have base (x : X) : SamePart (A.p x k) 0 := by
    have h0 : A.p x k = 0 := by
      funext z
      change lin (row k) _ = 0
      simp [row,lin]
    rw [h0]
    exact SamePart.refl _
  obtain ⟨a,m,b,hm,hl,_,c,hc,hh⟩ :=
    A.choose_end Finset.univ (Finset.mem_univ k) (Finset.mem_univ l) hkl base
  have ht (w : ℂ) (he : A.S Finset.univ a w⁻¹ = 0) : M.atGraph F (M.u a w⁻¹) = 0 := by
    refine M.recover d e k _ (expo_torus _) ?_
    simp only [chi_expo]
    simpa only [CurveFamily.S,exponentialSum,Finset.sum_apply,term] using! he
  refine ⟨a,⟨m,hm,⟨(e k).val,(e k).property,?_⟩,c,hc,?_⟩,?_⟩
  · intro v hv
    obtain ⟨l,he⟩ := e.surjective ⟨v,hv⟩
    have hrow : row l = asRow v - asRow (e k).val := by unfold row; rw [he]
    rw [← hrow]
    exact ⟨b l,hl l (Finset.mem_univ _)⟩
  · obtain ⟨U,hU,hi⟩ := M.simple a
    have hg := share a
    rw [← M.at_zero a,eventually_map] at hg
    filter_upwards [hh,annulus_event hg,annulus_event (eventually_mem_set.mpr hU)] with T hT hg hu
    obtain ⟨s,hs,hz⟩ := hT
    refine ⟨s,⟨?_,?_⟩,hs⟩
    · intro x hx y hy he
      exact inv_injective (hi (hu x (hz x hx).1) (hu y (hz y hy).1) he)
    · intro w hw
      obtain ⟨hw',hw'',he⟩ := hz w hw
      exact ⟨hw',hw'',ht w he,hg w hw' (ht w he)⟩
  · rw [← M.at_zero a,frequently_map]
    intro hn
    obtain ⟨T,⟨s,hs,hz⟩,ht',hT⟩ := (hh.and ((annulus_event hn).and (eventually_gt_atTop 0))).exists
    obtain ⟨w,hw⟩ := Finset.card_pos.mp (show 0 < s.card by
      exact_mod_cast (mul_pos hc (pow_pos hT m)).trans_le hs)
    exact ht' w (hz w hw).1 (ht w (hz w hw).2.2)

theorem graph_zero_nonunit {F G : fiberRing q} (a : X)
    (hf : ∃ᶠ p in 𝓝[≠] a, M.atGraph F p = 0)
    (hg : ∀ᶠ p in 𝓝[≠] a, M.atGraph F p = 0 → M.atGraph G p = 0) :
    ¬IsCoprime F G := by
  rintro ⟨U,V,h⟩
  have he := congrArg (M.atGerm a) h
  rw [map_add,map_mul,map_mul,M.atGerm_eq,M.atGerm_eq,M.atGerm_eq,M.atGerm_eq,map_one,
    ← Germ.coe_mul,← Germ.coe_mul,← Germ.coe_add] at he
  have hh : ∀ᶠ p in 𝓝[≠] a, M.atGraph U p * M.atGraph F p +
      M.atGraph V p * M.atGraph G p = 1 := by
    filter_upwards [Germ.coe_eq.mp he] with p hp
    exact congrFun hp (expo (M.point p))
  obtain ⟨p,hp,hg',he'⟩ := (hf.and_eventually (hg.and hh)).exists
  rw [hg' hp,hp,mul_zero,mul_zero,add_zero] at he'
  exact zero_ne_one he'

/-- A common-zero set on an end forces a genuinely multivariate obstruction
even after inverting every torus monomial. -/
theorem excludes_monomial {F G : fiberRing q} (a : X)
    (hf : ∃ᶠ p in 𝓝[≠] a, M.atGraph F p = 0)
    (hg : ∀ᶠ p in 𝓝[≠] a, M.atGraph F p = 0 → M.atGraph G p = 0)
    (U W : fiberRing q) (d : ExpIndex n) :
    U * F + W * G ≠ monomial d 1 := by
  intro h
  have he := congrArg (M.atGerm a) h
  have hm : M.atGerm a (monomial d 1) =
      ↑(fun _ : X => fun y : Vec n => ∏ i ∈ d.support, y i ^ d i) := by
    rw [atGerm,eval₂Hom_monomial,map_one,one_mul,Finsupp.prod]
    let H := Germ.coeRingHom (R := Vec n → ℂ) (𝓝[≠] a)
    have hv : (fun _ : X => fun y : Vec n => ∏ i ∈ d.support, y i ^ d i) =
        ∏ i ∈ d.support, (fun _ : X => fun y : Vec n => y i) ^ d i := by
      funext _ _
      simp [Finset.prod_apply]
    rw [hv]
    change _ = H _
    rw [map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_pow]
    rfl
  rw [map_add,map_mul,map_mul,M.atGerm_eq,M.atGerm_eq,M.atGerm_eq,M.atGerm_eq,hm,
    ← Germ.coe_mul,← Germ.coe_mul,← Germ.coe_add] at he
  obtain ⟨p,hp,hg',he'⟩ := (hf.and_eventually (hg.and (Germ.coe_eq.mp he))).exists
  have hh : M.atGraph U p * M.atGraph F p + M.atGraph W p * M.atGraph G p =
      ∏ i ∈ d.support, (expo (M.point p) i) ^ d i := congrFun he' (expo (M.point p))
  rw [hg' hp,hp,mul_zero,mul_zero,add_zero] at hh
  exact (Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (expo_torus _ i)) hh.symm

end FunctionCurve

/-- For a particular parent request, an omitted principal open gives
two relatively prime equations over the function field of its base curve.
The simultaneous vanishing below is on the exponential section only. -/
structure Collision {k : ℕ} (B : Set (Point k)) (f : (Coord k → ℂ) → ℂ)
    {K : Type} [Field K] [Algebra ℂ K] (q : (Point k → ℂ) →ₐ[ℂ] K)
    {X : Type} [TopologicalSpace X] (M : FunctionCurve X (functionField q) (addValue q))
    (F G : fiberRing q) : Prop where
  gen : Generic B q
  prime : Prime F
  equations : ∀ H, fiberEval q H = 0 ↔ F ∣ H
  fromOpen : ∃ H : MvPolynomial (Coord k) ℂ,
    (∀ z, f z = eval z H) ∧ G = aeval (liftCoord q) H
  separate : IsRelPrime F G
  noBezout : ¬IsCoprime F G
  noMonomial : ∀ U W d, U * F + W * G ≠ monomial d 1
  roots : ∃ a : X, M.mass F G a ∧ ∃ᶠ p in 𝓝[≠] a, M.atGraph F p = 0
  shared : ∀ a : X, ∀ᶠ p in 𝓝[≠] a, M.atGraph F p = 0 → M.atGraph G p = 0

theorem failed_open {f : (Coord n → ℂ) → ℂ} (hv : Hyp V) (hq : Generic V q)
    (pr : Principal V R f) (hn : ¬ Served V R)
    [CompactSpace X] [T1Space X] [ConnectedSpace X]
    (M : FunctionCurve X (functionField q) (addValue q))
    {F : fiberRing q} (hp : Prime F) (hF : ∀ H, fiberEval q H = 0 ↔ F ∣ H) :
    ∃ G, Collision V f q M F G := by
  obtain ⟨H,hH⟩ := as_polynomial pr.1
  let G := aeval (liftCoord q) H
  have hnd : ¬ F ∣ G := by
    intro hd
    have he := (hF G).mpr hd
    dsimp [G] at he
    simp only [comp_aeval_apply,eval_lift] at he
    have hq0 : q (fun p => f (coords p)) = 0 := by simp_rw [hH]; rwa [q_eval]
    obtain ⟨p,hp,hh⟩ := pr.2.1
    exact hh (hq.2 f pr.1 hq0 p hp)
  have share (a : X) : ∀ᶠ p in 𝓝[≠] a, M.atGraph F p = 0 → M.atGraph G p = 0 := by
    have he := M.specialize a H
    rw [M.atGerm_eq] at he
    filter_upwards [Germ.coe_eq.mp he,M.localize a hv.1 hq hF] with p h1 h2 hh
    have hm : graph (M.point p) ∈ V := h2 (expo _) (expo_torus _) hh
    exact (congrFun h1 (expo (M.point p))).trans ((hH _).symm.trans ((excluded_all pr hn _ hm).2))
  obtain ⟨a,hm,ha⟩ := M.end_roots hv hq hp.ne_zero ((hF F).mpr (dvd_refl _)) share
  exact ⟨G,hq,hp,hF,⟨H,hH,rfl⟩,hp.irreducible.isRelPrime_iff_not_dvd.mpr hnd,
    M.graph_zero_nonunit a ha (share a),M.excludes_monomial a ha (share a),⟨a,hm,ha⟩,share⟩

end EAC.ResultI
end
