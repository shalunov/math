import Brief922
import KW922G29
import IU491FreeBits
import E0Category

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

open Brief922 InvariantsUniversality InvariantsUniversality.HKLColoring
open InvariantsUniversality.Effective.KW922Eval
open InvariantsUniversality.Effective.KW922G17 InvariantsUniversality.Effective.KW922G29
open MeasureTheory Nat

namespace IU922

def F (x y : W) := ∃ R, ∀ r ≥ R, ∃ K, ∀ k ≥ K, x r k = y r k

def Ext (q : Q) : Set W := {x | ∀ r k, q r k = none ∨ q r k = some (x r k)}

def Below (p q : Q) := ∀ r, ∃ K, ∀ k ≥ K, q r k = none ∨ p r k = q r k

variable {x y z : W} {p q s : Q}

theorem F.refl (x : W) : F x x := ⟨0, fun _ _ => ⟨0, fun _ _ => rfl⟩⟩

theorem F.symm (h : F x y) : F y x := by
  obtain ⟨R,h⟩ := h
  refine ⟨R, fun r hr => ?_⟩
  obtain ⟨K,b⟩ := h r hr
  exact ⟨K, fun k hk => (b k hk).symm⟩

theorem F.trans (h : F x y) (g : F y z) : F x z := by
  obtain ⟨R,h⟩ := h
  obtain ⟨S,g⟩ := g
  refine ⟨max R S, fun r hr => ?_⟩
  obtain ⟨K,a⟩ := h r (le_of_max_le_left hr)
  obtain ⟨L,b⟩ := g r (le_of_max_le_right hr)
  exact ⟨max K L, fun k hk =>
    (a k (le_of_max_le_left hk)).trans (b k (le_of_max_le_right hk))⟩

theorem Below.refl (q : Q) : Below q q := fun _ => ⟨0, fun _ _ => .inr rfl⟩

theorem Below.trans (h : Below p q) (g : Below q s) : Below p s := by
  intro r
  obtain ⟨K,a⟩ := h r
  obtain ⟨L,b⟩ := g r
  refine ⟨max K L, fun k hk => ?_⟩
  rcases b k (le_of_max_le_right hk) with e | e
  · exact .inl e
  · rw [← e]
    exact a k (le_of_max_le_left hk)

theorem Below.mono (h : Below p q) : D p ⊆ D q := by
  rintro w ⟨R,g⟩
  refine ⟨R, fun r hr => ?_⟩
  obtain ⟨K,a⟩ := h r
  obtain ⟨L,b⟩ := g r hr
  refine ⟨max K L, fun k hk => ?_⟩
  rcases a k (le_of_max_le_left hk) with e | e
  · exact .inl e
  · rw [← e]
    exact b k (le_of_max_le_right hk)

theorem saturation : x ∈ D q ↔ ∃ y ∈ Ext q, F x y := by
  constructor
  · rintro ⟨R,h⟩
    refine ⟨fun r k => (q r k).getD (x r k), fun r k => ?_, R, fun r hr => ?_⟩
    · cases e : q r k <;> simp [e]
    obtain ⟨K,a⟩ := h r hr
    refine ⟨K, fun k hk => ?_⟩
    rcases a k hk with e | e <;> simp [e]
  · rintro ⟨w,hw,R,h⟩
    refine ⟨R, fun r hr => ?_⟩
    obtain ⟨K,a⟩ := h r hr
    refine ⟨K, fun k hk => ?_⟩
    rw [a k hk]
    exact hw r k

theorem sat_D (h : F x y) (g : x ∈ D q) : y ∈ D q := by
  obtain ⟨w,hw,hw'⟩ := saturation.mp g
  exact saturation.mpr ⟨w, hw, h.symm.trans hw'⟩

def prod (w : W) (u : X) : X := fun i => pair (flat w i) (u i)

def proj (a : X) : W := fun r k => (a (pair r k)).unpair.1 == 1

theorem proj_prod (w : W) (u : X) : proj (prod w u) = w := by
  funext r k
  simp [proj,prod,flat]

theorem cont_proj : Continuous proj := by
  refine continuous_pi fun r => continuous_pi fun k => ?_
  exact (continuous_of_discreteTopology (f := fun i : ℕ => i.unpair.1 == 1)).comp
    (continuous_apply (pair r k))

def E (B : Set X) : Setoid X where
  r a b := a = b ∨ a ∈ B ∧ b ∈ B ∧ F (proj a) (proj b)
  iseqv := by
    refine ⟨fun _ => .inl rfl, ?_, ?_⟩
    · rintro a b (e | ⟨ha,hb,h⟩)
      · exact .inl e.symm
      exact .inr ⟨hb,ha,h.symm⟩
    · rintro a b c (rfl | ⟨ha,hb,h⟩) g
      · exact g
      rcases g with rfl | ⟨_,hc,g⟩
      · exact .inr ⟨ha,hb,h⟩
      exact .inr ⟨ha,hc,h.trans g⟩

variable {B : Set X} {a b : X}

theorem invariant (h : (E B).r a b) (ha : a ∈ B) : b ∈ B :=
  h.elim (fun e => e ▸ ha) (fun g => g.2.1)

theorem on_domain (ha : a ∈ B) (hb : b ∈ B) :
    (E B).r a b ↔ F (proj a) (proj b) :=
  ⟨fun h => h.elim (fun e => e ▸ F.refl _) (fun g => g.2.2), fun h => .inr ⟨ha,hb,h⟩⟩

theorem off_domain (ha : a ∉ B) : (E B).r a b ↔ a = b :=
  ⟨fun h => h.resolve_right (fun g => ha g.1), Or.inl⟩

theorem closed (h : rc B) : IsClosed B := by
  obtain ⟨t,_,ht⟩ := h
  apply isOpen_compl_iff.mp
  apply isOpen_iff_forall_mem_open.mpr
  intro u hu
  obtain ⟨n,hn⟩ := not_forall.mp (mt (ht u).mpr hu)
  refine ⟨PiNat.cylinder u n, ?_, PiNat.isOpen_cylinder _ _ _, PiNat.mem_cylinder_iff.mpr
    (fun _ _ => rfl)⟩
  intro v hv hv'
  have he : pref v n = pref u n :=
    List.map_congr_left fun i hi => PiNat.mem_cylinder_iff.mp hv i (List.mem_range.mp hi)
  exact hn (he ▸ (ht v).mp hv' n)

def row (q : Q) (u : JPCube.Cantor) : W := fun r k => (q r k).getD (u r)

theorem row_mem (u : JPCube.Cantor) : row q u ∈ Ext q := by
  intro r k
  unfold row
  cases q r k <;> simp

theorem cont_row (q : Q) : Continuous (row q) := by
  refine continuous_pi fun r => continuous_pi fun k => ?_
  exact (continuous_of_discreteTopology (f := fun b : Bool => (q r k).getD b)).comp
    (continuous_apply r)

theorem row_iff (hq : Condition q) (u v : JPCube.Cantor) :
    F (row q u) (row q v) ↔ CubeTrace.E0 u v := by
  rw [CubeTrace.e0_iff_eventual]
  constructor
  · rintro ⟨R,h⟩
    refine ⟨R, fun r hr => ?_⟩
    obtain ⟨K,hK⟩ := h r hr
    obtain ⟨j,hj,hqj⟩ := hq r 0 K
    simpa only [row,hqj,Option.getD_none] using
      hK (column 0 j) (hj.trans (right_le_pair _ _))
  · rintro ⟨R,h⟩
    exact ⟨R, fun r hr => ⟨0, fun k _ => by simp only [row,h r hr]⟩⟩

theorem nonsmooth (hB : rc B) (hq : Condition q) (hc : Ext q ⊆ proj '' B) :
    ¬Smooth (Setoid.comap (fun a : B => a.val) (E B)) := by
  rintro ⟨f,hf,hred⟩
  let inst : PolishSpace B := (closed hB).polishSpace
  let pc : PolishSpace JPCube.Cantor := ⟨⟩
  let pp : PolishSpace (JPCube.Cantor × B) := ⟨⟩
  have ex (u : JPCube.Cantor) : ∃ a : B, proj a.val = row q u := by
    obtain ⟨a,ha,e⟩ := hc (row_mem u)
    exact ⟨⟨a,ha⟩,e⟩
  choose lift hl using ex
  have red (a b : B) : f a = f b ↔ F (proj a.val) (proj b.val) :=
    (hred a b).trans (on_domain a.property b.property)
  have ha (A : Set JPCube.Cantor) (hA : MeasurableSet A) :
      AnalyticSet ((f ∘ lift) ⁻¹' A) := by
    let T : Set (JPCube.Cantor × B) :=
      {p | row q p.1 = proj p.2.val} ∩ {p | f p.2 ∈ A}
    have hm : MeasurableSet T :=
      (isClosed_eq ((cont_row q).comp continuous_fst)
        (cont_proj.comp (continuous_subtype_val.comp continuous_snd))).measurableSet.inter
          ((hf.comp measurable_snd) hA)
    have e : (f ∘ lift) ⁻¹' A = Prod.fst '' T := by
      ext u
      constructor
      · intro hu
        exact ⟨(u,lift u),⟨(hl u).symm,hu⟩,rfl⟩
      · rintro ⟨⟨u,a⟩,⟨he,h⟩,rfl⟩
        have eq := (red (lift u) a).mpr (by
          rw [hl u, show row q u = proj a.val from he]
          exact F.refl _)
        exact (show f (lift u) ∈ A from eq.symm ▸ (show f a ∈ A from h))
    rw [e]
    exact hm.analyticSet.image_of_continuous continuous_fst
  have hm : Measurable (f ∘ lift) := fun A hA =>
    (ha A hA).measurableSet_of_compl (ha _ hA.compl)
  apply AnchorLookup.e0_nonsmooth_on_residual MeasurableSet.univ Filter.univ_mem
    (fun u => (f ∘ lift) u.val) (hm.comp measurable_subtype_coe)
  intro u v
  simp only [Function.comp_apply, red, hl, row_iff hq]

theorem global_nonsmooth (hB : rc B) (hq : Condition q) (hc : Ext q ⊆ proj '' B) :
    ¬Smooth (E B) := by
  rintro ⟨f,hf,h⟩
  exact nonsmooth hB hq hc ⟨fun a => f a.val, hf.comp measurable_subtype_coe,
    fun a b => h a.val b.val⟩

end IU922
