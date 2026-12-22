module
public import PfaffJacobian14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Local.Real14.Pfaff
open MvPolynomial
variable {n : ℕ}
def finiteOfSize {α : Type} {P : α→Prop} {k : ℕ} (h : Size P k) : {z|P z}.Finite := by
  by_contra ne
  obtain ⟨s,hs,e⟩ := Set.Infinite.exists_subset_card_eq ne (k+1)
  have := h s (fun z hz => hs hz);omega

theorem size_image {α β : Type} {A : Set α} {k : ℕ} (h : Size (·∈A) k) (f : α→β) :
    Size (·∈ f '' A) k := by
  classical
  let s := (finiteOfSize h).toFinset
  have e : (s : Set α) = A := by ext;simp [s]
  intro t ht
  apply (Finset.card_le_card (show t ⊆ s.image f from ?_)).trans
  · exact Finset.card_image_le.trans (h s (fun a ha => e ▸ (show a∈(s : Set α) from ha)))
  intro z hz
  obtain ⟨y,hy,rfl⟩ := ht z hz
  exact Finset.mem_image.mpr ⟨y,show y ∈ (s : Set α) from e.symm ▸ hy,rfl⟩

/-- On an embedded integral arc, finitely many critical points of its
ordinary polynomial contact determinant bound the number of crossings.
No root simplicity of the last equation is needed. -/
theorem arc_count (q : Fin n→Constraint (n+1)) (last : Constraint (n+1))
    {c d : ℝ→Space (n+1)} {D : Set ℝ} (order : D.OrdConnected)
    (inj : D.InjOn c) (hd : ∀ t∈D,HasDerivAt c (d t) t)
    (reg : ∀t∈D,d t≠0) (locus : ∀t∈D,∀i,(q i).holds (c t))
    {K : ℕ} (hK : Size (fun z => z∈ c '' D ∧ (∀i,(q i).holds z) ∧ eval z (jacobian (Fin.cons last q))=0) K) :
    Size (fun t => t∈D ∧ last.holds (c t)) (K+1) := by
  classical
  let cr := fun t => t∈D ∧ eval (c t) (jacobian (Fin.cons last q))=0
  have hcr : Size cr K := by
    intro s hs
    have h := hK (s.image c) (by
      intro z hz
      obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hz
      exact ⟨mem_image_of_mem _ (hs t ht).1,locus t (hs t ht).1,(hs t ht).2⟩)
    rwa [Finset.card_image_of_injOn (inj.mono (show ↑s ⊆ D from fun _ ht=>(hs _ ht).1))] at h
  let T := (finiteOfSize hcr).toFinset
  have num : T.card ≤ K := hcr T (fun t ht => by simpa [T] using ht)
  intro s hs
  apply (Finset.card_le_of_interleaved (t:=T) ?_).trans (Nat.add_le_add_right num 1)
  intro u hu v hv uv _
  have inc := ordConnected_def.mp order (hs u hu).1 (hs v hv).1
  have inside := Ioo_subset_Icc_self.trans inc
  obtain ⟨t,ht,_,e⟩ := jac_rolle q last uv
    (fun z hz => (hd z (inc hz)).continuousAt.continuousWithinAt)
    (fun z hz => hd z (inside hz)) (fun z hz=>reg z (inside hz))
    (fun z hz => locus z (inside hz)) (hs u hu).2 (hs v hv).2
  exact ⟨t,(finiteOfSize hcr).mem_toFinset.mpr ⟨inside ht,e⟩,ht⟩

/-- A finite family of embedded regular arcs and exceptional vertices yields a
point bound from a lower-leaf polynomial-critical bound. All bounds precede
point choices, and arcs need not be disjoint. -/
theorem arc_cover_count {m k J : ℕ} {X : Set (Space (n+1))} (q : Fin n→Constraint (n+1))
    (last : Constraint (n+1)) (V : Finset (Space (n+1))) (c d : Fin J→ℝ→Space (n+1))
    (D : Fin J→Set ℝ) (ho : ∀j,(D j).OrdConnected) (hi : ∀j,(D j).InjOn (c j))
    (hd : ∀j t,t∈D j → HasDerivAt (c j) (d j t) t) (rg : ∀j t,t∈D j → d j t≠0)
    (hit : ∀z∈X,z ∈ V ∨ ∃j,z∈c j '' D j)
    (sub : ∀j t,t∈D j → c j t ∈ X) (H : ∀z∈X,∀i,(q i).holds z) (nv : V.card≤m)
    (count : Size (fun z=>z∈X ∧ eval z (jacobian (Fin.cons last q))=0) k) :
    Size (fun z=>z∈X ∧ last.holds z) (m+J*(k+1)) := by
  classical
  let A j := {t|t∈D j ∧ last.holds (c j t)}
  have h (j) : Size (fun z=>z∈c j '' A j) (k+1) := by
    apply size_image
    apply arc_count q last (ho j) (hi j) (hd j) (rg j) (fun t ht=>H _ (sub j t ht))
    intro s hs
    apply count s
    intro z hz
    obtain ⟨⟨t,ht,rfl⟩,_,e⟩ := hs z hz
    exact ⟨sub j t ht,e⟩
  have hv : Size (fun z => z∈V) m := fun s hs => (Finset.card_le_card hs).trans nv
  have hc := Size.cover (fun j z => z∈c j '' A j) (P:=fun z => ∃j,z∈c j '' A j) (fun _ h=>h) h
  rw [Fintype.card_fin] at hc
  apply hv.combine hc
  rintro z ⟨hz,hh⟩
  rcases hit z hz with hv|⟨j,t,ht,rfl⟩
  · exact Or.inl hv
  exact Or.inr ⟨j,t,⟨ht,hh⟩,rfl⟩
end EAC.ResultI.Count.HP.Local.Real14.Pfaff
end
