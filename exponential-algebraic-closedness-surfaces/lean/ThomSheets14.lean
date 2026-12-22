module
public import ThomClosure14
public import RankedBase14
@[expose] public section
noncomputable section
open Set Filter Topology Polynomial
namespace EAC.ResultI.Count.HP.Uniform.SurfaceSigns
open SurfaceCount Exact14
variable {I : Type}

def Tags (q : Equation I 2) (j : Fin 3) := Fin ((rotateQ (orientation j) q).natDegree+1) → Fin 3

def labelHeight (q : Equation I 2) (j : Fin 3) (x : I → ℝ) (z : Space 3) : Tags q j :=
  let e := orientation j
  fun k => sgn3 (jetVal (rotateQ e q) k x (baseAt e z,z (e 0)))

def tagged (q : Equation I 2) (j : Fin 3) (F : (I → ℝ) → Set (Space 3)) (s : Tags q j) (x : I → ℝ) :=
  {z ∈ F x | labelHeight q j x z = s}

theorem tagged_format (q : Equation I 2) (j : Fin 3) {F : (I → ℝ) → Set (Space 3)}
    (hf : Format false F) (s : Tags q j) : Format false (tagged q j F s) := by
  let e := orientation j
  let U := joint (parameters I) (vars 3)
  have hx : V false U Prod.fst := fun i => .var (.inl ⟨_,⟨i,rfl⟩,rfl⟩)
  have hz : V false U Prod.snd := fun k => .var (.inr ⟨_,⟨k,rfl⟩,rfl⟩)
  have HH (k : Fin ((rotateQ e q).natDegree+1)) :
      Form false U (fun a => labelHeight q j a.1 a.2 k = s k) := by
    apply signForm (s k)
    exact valExpr (derivative^[k.val] (rotateQ e q)) hx
      (z := fun a => Local.put (a.2 (e 0)) (baseAt e a.2)) (putTerms (s := fun a => a.2 (e 0)) (hz (e 0)) (fun i => hz (e i.succ)))
  exact hf.conj ((Form.all _ HH).congr fun _ => funext_iff.symm)

theorem oriented_nonzero (q : Equation I 2) (j : Fin 3) (x : I → ℝ)
    (v : Space 2) (t : ℝ) (hz : putL (orientation j) (v,t) ∈ sector q j x) :
    sp (rotateQ (orientation j) q) x v ≠ 0 := by
  let e := orientation j
  let z := putL e (v,t)
  obtain ⟨g,_,he,_,hu,_,_⟩ := sector_branches q x z j hz
  change g (baseAt e z) = z (e 0) at he
  change ∀ᶠ w in 𝓝 (baseAt e z,z (e 0)), val q (x,putL e w) = 0 → g w.1 = w.2 at hu
  have hb : baseAt e z = v := base_put e _ _
  have h0 : z (e 0) = t := putL_coord e _ 0
  rw [hb,h0] at he hu
  intro hn
  have hlim : Tendsto (fun y : ℝ => (v,y)) (𝓝 t) (𝓝 (v,t)) :=
    (continuous_const.prodMk continuous_id).continuousAt
  have hsing : ∀ᶠ y in 𝓝 t, y = t := by
    filter_upwards [hlim.eventually hu] with y hy
    have hq : val q (x,putL e (v,y)) = 0 := by
      rw [← rotate_eval,hn];simp
    exact (hy hq).symm.trans he
  have h : t ∈ interior ({t} : Set ℝ) := mem_interior_iff_mem_nhds.mpr hsing
  simp at h

theorem tagged_unique (q : Equation I 2) (j : Fin 3) {F : (I → ℝ) → Set (Space 3)}
    (hf : ∀ x, F x ⊆ sector q j x) (s : Tags q j) (x : I → ℝ) (v : Space 2) :
    Set.Subsingleton {t | putL (orientation j) (v,t) ∈ tagged q j F s x} := by
  let e := orientation j
  let Q := rotateQ e q
  intro a ha b hb
  have root (t) (h : putL e (v,t) ∈ F x) : (sp Q x v).eval t = 0 :=
    (rotate_eval e q x v t).trans (hf _ h).1.2.1
  apply thom_unique (oriented_nonzero q j x v a (hf _ ha.1)) (show (sp Q x v).natDegree ≤ Q.natDegree from natDegree_map_le)
    (root a ha.1) (root b hb.1)
  intro k hk
  let l : Fin (Q.natDegree+1) := ⟨k,by omega⟩
  have eq := (congrFun ha.2 l).trans (congrFun hb.2 l).symm
  simpa only [labelHeight,base_put,putL_coord,Local.put,Fin.cons_zero,jetVal_eq] using eq

def sheetFn (e : Equiv.Perm (Fin 3)) (F : (I → ℝ) → Set (Space 3)) (x : I → ℝ) (v : Space 2) :=
  first (pivotRel e F) (Sum.elim x v) 0

theorem sheetFn_form (e : Equiv.Perm (Fin 3)) {F : (I → ℝ) → Set (Space 3)}
    (hf : Format false F) : SliceGraph false (sheetFn e F) := by
  intro α U x v y hx hv hy
  apply first_form (R := pivotRel e F) (pivotForm e hf) (x := fun a => Sum.elim (x a) (v a)) _ (c 0) hy
  rintro (i|k)
  · exact hx i
  exact hv k

theorem tagged_value (q : Equation I 2) (j : Fin 3) {F : (I → ℝ) → Set (Space 3)}
    (hf : ∀ x, F x ⊆ sector q j x) (s : Tags q j) (x : I → ℝ) (v : Space 2) (t : ℝ)
    (h : putL (orientation j) (v,t) ∈ tagged q j F s x) :
    sheetFn (orientation j) (tagged q j F s) x v = t :=
  first_least (R := pivotRel (orientation j) (tagged q j F s)) (x := Sum.elim x v) (t := 0)
    ⟨h,fun _ hy => (tagged_unique q j hf s x v h hy).le⟩

def sheetDomain (q : Equation I 2) (j : Fin 3) (F : (I → ℝ) → Set (Space 3)) (s : Tags q j) :=
  branchDomain (orientation j) (tagged q j F s) (sheetFn (orientation j) (tagged q j F s))

theorem sheet_continuous (q : Equation I 2) (j : Fin 3) {F : (I → ℝ) → Set (Space 3)}
    (hf : ∀ x, F x ⊆ sector q j x) (s : Tags q j) (x : I → ℝ) :
    ContinuousOn (sheetFn (orientation j) (tagged q j F s) x) (sheetDomain q j F s x) := by
  let e := orientation j
  let Q := rotateQ e q
  let g := sheetFn e (tagged q j F s) x
  have H (v) (hv : v ∈ sheetDomain q j F s x) : putL e (v,g v) ∈ sector q j x := hf _ hv.1
  apply thom_continuous Q x _ g s
  · intro v hv
    simpa only [putL_coord,Local.put,Fin.cons_zero] using (H v hv).1.1 (e 0)
  · exact fun v hv => oriented_nonzero q j x v _ (H v hv)
  · exact fun v hv => (rotate_eval e q x v _).trans (H v hv).1.2.1
  intro v hv k
  have he := congrFun hv.2 k
  simpa only [labelHeight,base_put,putL_coord,Local.put,Fin.cons_zero] using he

theorem local_sheet (q : Equation I 2) (j : Fin 3) {F : (I → ℝ) → Set (Space 3)}
    (hf : ∀ x, F x ⊆ sector q j x) (s : Tags q j) (x : I → ℝ) (v : Space 2)
    (hv : v ∈ sheetDomain q j F s x) :
    let e := orientation j
    let g := sheetFn e (tagged q j F s) x
    ∃ h : Space 2 → ℝ, AnalyticAt ℝ h v ∧ h v = g v ∧
      g =ᶠ[𝓝[sheetDomain q j F s x] v] h ∧ (∀ i, |part h v i| ≤ 1) ∧
      (∀ᶠ a in 𝓝 v, val q (x,putL e (a,h a)) = 0) ∧
      (∀ᶠ w in 𝓝 (v,g v), val q (x,putL e w) = 0 → h w.1 = w.2) := by
  let e := orientation j
  let g := sheetFn e (tagged q j F s) x
  let z := putL e (v,g v)
  have hz : z ∈ sector q j x := hf _ hv.1
  obtain ⟨h,ha,he,hs,hu,hb,_⟩ := sector_branches q x z j hz
  have hb' : baseAt e z = v := base_put e _ _
  have h0 : z (e 0) = g v := putL_coord e _ 0
  change AnalyticAt ℝ h (baseAt e z) at ha
  change h (baseAt e z) = z (e 0) at he
  change ∀ᶠ a in 𝓝 (baseAt e z), val q (x,putL e (a,h a)) = 0 at hs
  change ∀ᶠ w in 𝓝 (baseAt e z,z (e 0)), val q (x,putL e w) = 0 → h w.1 = w.2 at hu
  change ∀ i, |part h (baseAt e z) i| ≤ 1 at hb
  rw [hb'] at ha hs hb
  rw [hb',h0] at he hu
  refine ⟨h,ha,he,?_,hb,hs,hu⟩
  have hg : ContinuousWithinAt g (sheetDomain q j F s x) v := sheet_continuous q j hf s x v hv
  have H := (continuousWithinAt_id.prodMk hg).tendsto.eventually hu
  filter_upwards [H,self_mem_nhdsWithin] with w hw hD
  exact (hw (hf _ hD.1).1.2.1).symm

/-- Fixed finite descriptor, *one* height, no competing ranks, and an actual
uniform doubled-square base atlas for precisely the tagged projection. -/
theorem sheet_base [Fintype I] (q : Equation I 2) (j : Fin 3) {F : (I → ℝ) → Set (Space 3)}
    (hF : Format false F) (hf : ∀ x, F x ⊆ sector q j x) (s : Tags q j) (hr : 0 < r) :
    ∃ K B : ℕ, ∀ x, DoubleCover r K B (sheetDomain q j F s x) := by
  let e := orientation j
  let T := tagged q j F s
  let g := sheetFn e T
  have hT := tagged_format q j hF s
  have hg : SliceGraph false g := sheetFn_form e hT
  obtain ⟨K,B,H⟩ := planar scalar_false (domain_form e hT hg) hr
  refine ⟨K*9,B,fun x => double_cover (H x ?_)⟩
  intro v hv i
  have hsec := hf x hv.1
  simpa only [putL_coord,Local.put,Fin.cons_succ] using hsec.1.1 (e i.succ)

end EAC.ResultI.Count.HP.Uniform.SurfaceSigns
end
