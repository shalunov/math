module
public import UnboundedWitness14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Local.Real14.Pfaff
variable {S X : Type}
theorem cmp_loc {a t : ℝ} (ne : t≠a) :
    ∀ᶠ y in 𝓝 t, (a≤y↔a≤t) ∧ (a<y↔a<t) ∧ (y≤a↔t≤a) ∧ (y<a↔t<a) := by
  rcases ne.lt_or_gt with h|h
  · filter_upwards [gt_mem_nhds h] with y hy; simp [h,hy,h.not_ge,hy.not_ge,h.not_gt,hy.not_gt,h.le,hy.le]
  filter_upwards [lt_mem_nhds h] with y hy;simp [h,hy,h.not_ge,hy.not_ge,h.not_gt,hy.not_gt,h.le,hy.le]

/-- The two endpoint numbers are sufficient even for empty or unbounded
output, or for half-open fibres, and do not need to be definable. -/
theorem connected_stable {A : Set ℝ} (h : IsPreconnected A) {t : ℝ}
    (hinf : t≠sInf A) (hsup : t≠sSup A) : ∀ᶠ y in 𝓝 t, y∈A ↔ t∈A := by
  obtain H := h.mem_intervals
  simp only [mem_insert_iff,mem_singleton_iff] at H
  filter_upwards [cmp_loc hinf,cmp_loc hsup] with y hl hr
  have swap (V : Set ℝ) (e:A=V) (hv:y∈V↔t∈V) : y∈A↔t∈A := e ▸ hv
  rcases H with H|H|H|H|H|H|H|H|H|H <;> apply swap _ H <;>
    first | exact and_congr hl.1 hr.2.2.1 | exact and_congr hl.1 hr.2.2.2 |
      exact and_congr hl.2.1 hr.2.2.1 | exact and_congr hl.2.1 hr.2.2.2 |
      exact hl.1 | exact hl.2.1 | exact hr.2.2.1 | exact hr.2.2.2 | simp

theorem union_stable {J : Type} [Fintype J] (D : J→Set ℝ) (h : ∀j,IsPreconnected (D j)) :
    ∃ T : Finset ℝ,T.card≤2*Fintype.card J ∧ ∀t∉T, ∀ᶠ y in 𝓝 t, y∈⋃j,D j ↔ t∈⋃j,D j := by
  classical
  let A := Finset.univ.image (fun j=>sInf (D j))
  let B := Finset.univ.image (fun j=>sSup (D j))
  refine ⟨A∪B,?_,fun t ht=>?_⟩
  · exact (Finset.card_union_le ..).trans (by
      have ha : A.card≤Fintype.card J := Finset.card_image_le
      have hb : B.card≤Fintype.card J := Finset.card_image_le
      omega)
  have ev (j:J) := connected_stable (h j) (t:=t)
    (fun e=>ht (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,e.symm⟩)))
    (fun e=>ht (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,e.symm⟩)))
  filter_upwards [eventually_all.mpr ev] with y hy
  simp only [mem_iUnion]
  exact exists_congr hy

/-- A scalar family with uniform finite boundaries decomposes into a
uniform number of preconnected source pieces (all endpoint cases included). -/
theorem boundary_cells {P : S×ℝ→Prop} (hp : BoundaryFinite P) : ∃K,∀x,∃D:Fin K→Set ℝ,
    (∀i,IsPreconnected (D i)) ∧ {t|P (x,t)}=⋃i,D i := by
  classical
  obtain ⟨K,H⟩ := hp;refine ⟨3^K,fun x=>?_⟩
  obtain ⟨T,hT,out⟩ := H x
  let e := Fintype.equivFin (T→Fin 3)
  let N := Fintype.card (T→Fin 3)
  have hN : N≤3^K := by simp only [N,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe];exact Nat.pow_le_pow_right (by decide) hT
  let D : Fin (3^K)→Set ℝ := fun i=>if h:i.val<N then {t|P (x,t)}∩signCell T (e.symm ⟨i.val,h⟩) else ∅
  refine ⟨D,fun i=>?_,?_⟩
  · dsimp only [D];split
    · exact segment_connected out _
    exact isPreconnected_empty
  ext t;constructor
  · intro ht
    let tag := fun j:T=>Uniform.SurfaceSigns.sgn3 (t-j.val)
    refine mem_iUnion.mpr ⟨(e tag).castLE hN,?_⟩
    dsimp only [D,Fin.val_castLE];rw [dite_eq_left (e tag).isLt]
    exact ⟨ht,by change t∈signCell T (e.symm (e tag));rw [e.symm_apply_apply];intro; rfl⟩
  intro ht;obtain ⟨i,hi⟩ := mem_iUnion.mp ht
  dsimp only [D] at hi;split at hi
  · exact hi.1
  exact hi.elim

/-- Every continuously swept witness band over a one-dimensional base of
uniformly finite boundary also has uniformly finite boundary in its scalar
projection, without a monotonicity assumption on the endpoints. -/
theorem band_boundary {P : S×ℝ→Prop} (hp : BoundaryFinite P) (l u : S→ℝ→ℝ)
    (hl : ∀x,ContinuousOn (l x) {t|P (x,t)}) (hu : ∀x,ContinuousOn (u x) {t|P (x,t)})
    (V : Set ℝ) (hv : IsPreconnected V) : BoundaryFinite
      (fun z:S×ℝ=> ∃t,P (z.1,t) ∧ ∃s∈V,z.2=(1-s)*l z.1 t+s*u z.1 t) := by
  classical
  obtain ⟨K,H⟩ := boundary_cells hp;refine ⟨2*K,fun x=>?_⟩
  obtain ⟨D,cd,ed⟩ := H x
  let f := fun w:ℝ×ℝ=>(1-w.2)*l x w.1+w.2*u x w.1
  let B (i:Fin K) := f '' (D i ×ˢ V)
  have sub i : D i⊆{t|P (x,t)} := ed ▸ subset_iUnion D i
  have hc i : IsPreconnected (B i) := by
    apply ((cd i).prod hv).image
    have fst : ContinuousOn Prod.fst (D i ×ˢ V) := continuous_fst.continuousOn
    have ml : MapsTo Prod.fst (D i ×ˢ V) {t|P (x,t)} := fun w hw=>sub i hw.1
    exact ((continuousOn_const.sub continuous_snd.continuousOn).mul ((hl x).comp fst ml)).add
      (continuous_snd.continuousOn.mul ((hu x).comp fst ml))
  have eq (y:ℝ) : y∈⋃i,B i ↔ ∃t,P (x,t) ∧ ∃s∈V,y=(1-s)*l x t+s*u x t := by
    constructor
    · rintro h;obtain ⟨i,w,hw,he⟩ := mem_iUnion.mp h
      exact ⟨w.1,sub i hw.1,w.2,hw.2,he.symm⟩
    rintro ⟨t,ht,s,hs,rfl⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp (ed ▸ (show t∈{s|P (x,s)} from ht))
    exact mem_iUnion.mpr ⟨i,(t,s),⟨hi,hs⟩,rfl⟩
  obtain ⟨T,hT,out⟩ := union_stable B hc
  exact ⟨T,by simpa using hT,fun t ht=>(out t ht).mono fun y hy=>(eq y).symm.trans (hy.trans (eq t))⟩
end EAC.ResultI.Count.HP.Local.Real14.Pfaff
