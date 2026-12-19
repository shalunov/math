module
public import Independence
@[expose] public section
noncomputable section
open Set Metric Filter Topology
namespace EAC.ResultI

variable {f : ℂ → ℂ}

theorem meromorphic_lead (hf : MeromorphicAt f 0) :
    ∃ (d : ℕ) (a : ℂ), Leading f d a ∧ (0 < d → a ≠ 0) ∧ (d = 0 → SamePart f 0) := by
  by_cases h : polar f
  · obtain ⟨d,hd,b,hb,he⟩ := polar_lead hf h
    exact ⟨d,b,he,fun _ => hb,fun he => (hd.ne' he).elim⟩
  · obtain ⟨u,hu,he⟩ := hf.meromorphicOrderAt_nonneg_iff.mp (not_lt.mp h)
    refine ⟨0,u 0,?_,by simp,fun _ => ⟨u,hu,by rwa [sub_zero]⟩⟩
    simp only [Leading,pow_zero,one_mul]
    exact (hu.continuousAt.continuousWithinAt (s := {0}ᶜ)).congr' he.symm

theorem raise_lead {d e : ℕ} {a : ℂ} (h : Leading f d a) (hd : d < e) :
    Leading f e 0 := by
  have h0 : Tendsto (fun z => z^(e-d)) (𝓝[≠] (0:ℂ)) (𝓝 0) := by
    simpa only [id_eq,zero_pow (by omega : e-d ≠ 0)] using!
      ((tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0:ℂ)) (s := {0}ᶜ))).pow (e-d))
  have H := h0.mul h
  rw [zero_mul] at H
  apply H.congr'
  filter_upwards with z
  rw [← mul_assoc,← pow_add,Nat.sub_add_cancel hd.le]

variable {ι X : Type} [TopologicalSpace X]

theorem CurveFamily.maximum (C : CurveFamily X ι) (s : Finset ι) (x : X)
    {i j : ι} (hi : i ∈ s) (hj : j ∈ s) (hzero : SamePart (C.p x i) 0)
    (hp : ¬SamePart (C.p x j) 0) :
    ∃ (d : ℕ) (a : ι → ℂ), 0 < d ∧ (∀ k ∈ s, Leading (C.p x k) d (a k)) ∧
      ∃ k ∈ s, ∃ l ∈ s, a k ≠ a l := by
  classical
  choose m b hm using fun k => meromorphic_lead (C.phase x k)
  obtain ⟨l,hl,hmax⟩ := Finset.exists_max_image s m ⟨j,hj⟩
  have hpos : 0 < m l := lt_of_lt_of_le
    (Nat.pos_of_ne_zero fun h => hp ((hm j).2.2 h)) (hmax j hj)
  let a (k : ι) := if m k = m l then b k else 0
  have lim (k) (hk : k ∈ s) : Leading (C.p x k) (m l) (a k) := by
    dsimp [a]
    split_ifs with h
    · rw [← h]; exact (hm k).1
    · exact raise_lead (hm k).1 ((hmax k hk).lt_of_ne h)
  have hz : Leading 0 (m l) 0 := by simp [Leading]
  have hi0 := hzero.lead hpos (lim i hi) hz
  refine ⟨m l,a,hpos,lim,l,hl,i,hi,?_⟩
  rw [hi0]
  simpa only [a,ite_true] using (hm l).2.1 hpos

theorem CurveFamily.choose_end [T1Space X] [PreconnectedSpace X] (C : CurveFamily X ι)
    (s : Finset ι) {i j : ι} (hi : i ∈ s) (hj : j ∈ s) (hne : i ≠ j)
    (hz : ∀ x, SamePart (C.p x i) 0) :
    ∃ (x : X) (d : ℕ) (a : ι → ℂ), 0 < d ∧ (∀ k ∈ s, Leading (C.p x k) d (a k)) ∧
      (∃ k ∈ s, ∃ l ∈ s, a k ≠ a l) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ T : ℝ in atTop, ∃ roots : Finset ℂ,
        c*T^d ≤ roots.card ∧ ∀ z ∈ roots, T < ‖z‖ ∧ ‖z‖ < 2*T ∧ C.S s x z⁻¹ = 0 := by
  obtain ⟨x,h⟩ := C.varies i j hne
  obtain ⟨d,a,hd,hl,hv⟩ := C.maximum s x hi hj (hz x) (fun he => h ((hz x).chain he.swap))
  exact ⟨x,d,a,hd,hl,hv,C.many s x hd a hl hv⟩
end EAC.ResultI
end
