module
public import FlowProjection14
public import ThomClosure14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Local.Real14.Pfaff
open Uniform.SurfaceSigns
variable {S X : Type}
theorem thin_const {Z : Set ℝ} (hz : interior Z=∅) {D : Set ℝ} (hd : IsPreconnected D)
    (hs : D⊆Z) : D.Subsingleton := by
  have no {a d:ℝ} (ha:a∈D) (hd':d∈D) (e:a<d) : False := by
    have sub : Ioo a d ⊆ Z := Ioo_subset_Icc_self.trans ((hd.Icc_subset ha hd').trans hs)
    have hi := interior_maximal sub isOpen_Ioo
    exact (hz ▸ hi : Ioo a d ⊆ (∅:Set ℝ)) (exists_between e).choose_spec
  intro a ha d hd'
  exact le_antisymm (le_of_not_gt fun e=>no hd' ha e) (le_of_not_gt fun e=>no ha hd' e)

/-- Uniformly bounded number of preconnected witness pieces suffices for
an arbitrary continuous coordinate projection with empty interior. The
pieces need not be compact, definable, or cut into arcs. -/
theorem projection_size [TopologicalSpace X] {k : ℕ} {W : Set X} (g : X→ℝ) (hg : ContinuousOn g W)
    (pieces : ∃D:Fin k→Set X,(∀i,IsPreconnected (D i)) ∧ W=⋃i,D i)
    (thin : interior (g '' W)=∅) : Size (fun t=>t∈g '' W) k := by
  obtain ⟨D,hD,e⟩ := pieces
  have sub i : D i⊆W := e ▸ subset_iUnion D i
  have cover : Size (fun t=>t∈g '' W) (Fintype.card (Fin k)*1) := by
    apply Size.cover (fun i y=>y∈g '' D i)
    · rintro z ⟨x,hx,rfl⟩
      obtain ⟨i,hi⟩ := mem_iUnion.mp (e ▸ hx)
      exact ⟨i,x,hi,rfl⟩
    intro i
    exact Size.singleton (fun _ _ hx hy=>thin_const thin ((hD i).image g (hg.mono (sub i)))
      (image_mono (sub i)) hx hy)
  simpa using cover

def signCell (T : Finset ℝ) (e : T→Fin 3) := {u:ℝ|∀i:T,sgn3 (u-i.val)=e i}
theorem signCell_connected (T : Finset ℝ) (e : T→Fin 3) : IsPreconnected (signCell T e) := by
  apply isPreconnected_iff_ordConnected.mpr
  constructor
  intro x hx y hy u hu j
  exact le_antisymm ((sgn3_mono (sub_le_sub_right hu.2 _)).trans_eq (hy j))
    ((hx j).symm ▸ sgn3_mono (sub_le_sub_right hu.1 _))

theorem segment_connected {T : Finset ℝ} {A : Set ℝ} (h : ∀t∉T,∀ᶠ s in 𝓝 t,s∈A ↔ t∈A)
    (e : T→Fin 3) : IsPreconnected (A∩signCell T e) := by
  classical
  let Z := signCell T e
  by_cases touch : ∃t∈Z,t∈T
  · obtain ⟨t,ht,hT⟩ := touch
    apply Set.Subsingleton.isPreconnected
    have single {u : ℝ} (hu:u∈Z) : u=t := by
      have eq := (hu ⟨t,hT⟩).trans (ht ⟨t,hT⟩).symm
      change sgn3 (u-t)=sgn3 (t-t) at eq
      simp only [sub_self,sgn3,lt_irrefl,ite_false,ite_true] at eq
      split_ifs at eq <;> first | omega | linarith
    exact fun a ha b hb=>(single ha.2).trans (single hb.2).symm
  have inc : Z ⊆ interior A ∪ interior Aᶜ := by
    intro t ht
    have ne : t∉T := fun hm=>touch ⟨t,ht,hm⟩
    by_cases ha:t∈A
    · exact Or.inl (mem_interior_iff_mem_nhds.mpr ((h t ne).mono fun _ eq=>eq.mpr ha))
    exact Or.inr (mem_interior_iff_mem_nhds.mpr ((h t ne).mono fun _ eq hm=>ha (eq.mp hm)))
  have dis : Disjoint (interior A) (interior Aᶜ) := disjoint_compl_right.mono interior_subset interior_subset
  rcases (signCell_connected T e).subset_or_subset isOpen_interior isOpen_interior dis inc with q|q
  · have eq : A∩signCell T e = Z := inter_eq_right.mpr (q.trans interior_subset)
    rw [eq];exact signCell_connected _ _
  have eq : A∩signCell T e=∅ := eq_empty_iff_forall_notMem.mpr fun z hz=> (interior_subset (s:=Aᶜ) (q hz.2)) hz.1
  rw [eq];exact isPreconnected_empty

theorem branch_size {P : S×ℝ→Prop} (hp : BoundaryFinite P) (g : S→ℝ→ℝ) :
    ∃K,∀x,(ContinuousOn (g x) {t|P (x,t)}) → interior (g x '' {t|P (x,t)})=∅ →
      Size (fun y=>y∈g x '' {t|P (x,t)}) K := by
  classical
  obtain ⟨K,H⟩ := hp
  refine ⟨3^K,fun x hc he=>?_⟩
  obtain ⟨T,hT,loc⟩ := H x
  let e := Fintype.equivFin (T→Fin 3)
  let D := fun j:Fin (Fintype.card (T→Fin 3))=>{t|P (x,t)}∩signCell T (e.symm j)
  have cover : {t|P (x,t)}= ⋃j,D j := by
    ext t;constructor
    · intro ht
      let label := fun j:T=>sgn3 (t-j.val)
      refine mem_iUnion.mpr ⟨e label,ht,?_⟩
      change t∈signCell T (e.symm (e label));rw [e.symm_apply_apply];intro; rfl
    exact fun ht=>(mem_iUnion.mp ht).choose_spec.1
  apply (projection_size (g x) hc ⟨D,fun j=>segment_connected loc _,cover⟩ he).mono
  simp only [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe]
  exact Nat.pow_le_pow_right (by decide) hT
end EAC.ResultI.Count.HP.Local.Real14.Pfaff
