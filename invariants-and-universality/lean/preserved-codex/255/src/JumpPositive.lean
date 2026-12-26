import JumpPrefix

open Set Filter Function TopologicalSpace MeasureTheory
open scoped Topology
open InvariantsUniversality.LeastSupports.IdealField

namespace InvariantsUniversality.LeastSupports.IdealJumpPortable

theorem recurrent_subtype {J : Set ℕ} (hJ : J = {0} ∨ J = univ)
    {m : ℕ → ℕ} (hpos : ∀ n, 1 ≤ m n) (hm : Tendsto m atTop atTop) :
    RecurrentChoice J m := by
  classical
  intro F
  have h0 : 0 ∈ J := hJ.elim (fun h => h.symm ▸ mem_singleton 0)
    (fun h => h.symm ▸ mem_univ 0)
  let _ : Nonempty J := ⟨⟨0,h0⟩⟩
  obtain ⟨e⟩ : Nonempty (ℕ ≃ (J × ℕ) × ℕ) := nonempty_equiv_of_countable
  let k (n : ℕ) := Nat.log 2 (m n)
  obtain ⟨r,hr,hy⟩ := tagged_limits hJ e F (scheduling hm)
  choose y h using hy
  let D (n : ℕ) := Finset.univ.image (y n)
  refine ⟨r,hr,D,fun n => ⟨?_,?_⟩,?_⟩
  · have card : (Finset.univ : Finset (Fin (k n) → Bool)).card = 2 ^ k n := by
      simp
    exact Finset.card_image_le.trans (card.trans_le
      (Nat.pow_log_le_self 2 (Nat.ne_of_gt (hpos n))))
  · intro x
    let w := bits e (k n) x
    refine ⟨y n w,Finset.mem_image.2 ⟨w,Finset.mem_univ _,rfl⟩,?_⟩
    have hx := h n w x
    have E : forceBits e w x = x := force_self e (k n) x
    rwa [E] at hx
  · intro n z hz x
    obtain ⟨w,_,rfl⟩ := Finset.mem_image.1 hz
    exact ⟨forceBits e w x,force_same e w x,h n w x⟩

variable {L M : Type} [Countable L] [Countable M]

theorem arrayPolish (A : Type) [Countable A] : PolishSpace (CellBase A) := by
  let _ : IsCompletelyMetrizableSpace (ℕ → Bool) := by
    let _ := PiNat.metricSpace (E := fun _ => Bool)
    let _ := PiNat.completeSpace (E := fun _ => Bool)
    infer_instance
  infer_instance

attribute [local instance] arrayPolish

/-- Transport only the column labels. Each target and its ideal
assignment at the corresponding array are unchanged. -/
def pull (e : L ≃ M) (F : Field M) : Field L where
  Y := F.Y
  top := F.top
  pol := F.pol
  meas := F.meas
  borelY := F.borelY
  I := F.I ∘ (relabel e).symm
  ideal := ⟨fun _ => F.ideal.empty _,fun _ => F.ideal.down _,fun _ => F.ideal.unions _⟩
  inv := fun x y h => F.inv _ _ fun j => h (e.symm j)
  ccc := fun _ => F.ccc _
  test := by
    intro D _ _ A hm
    let H := relabel e
    let f (p : CellBase M × D × F.Y) := (H p.1,p.2)
    let g (q : CellBase L × D) := (H.symm q.1,q.2)
    have hf : Measurable f := (H.continuous.measurable.comp measurable_fst).prodMk measurable_snd
    have hg : Measurable g :=
      (H.symm.continuous.measurable.comp measurable_fst).prodMk measurable_snd
    have h := (F.test D (f ⁻¹' A) (hm.preimage hf)).preimage hg
    simpa only [preimage,g,f,mem_ofPred_eq,H.apply_symm_apply,comp_apply] using h
  R := (fun q : CellBase L × F.Y => ((relabel e).symm q.1,q.2)) ⁻¹' F.R
  analytic := F.analytic.preimage
    (((relabel e).symm.continuous.comp continuous_fst).prodMk continuous_snd)
  positive := fun _ => F.positive _

theorem recurrent {J : Set ℕ} (hJ : J = {0} ∨ J = univ) (e : J ≃ L)
    {m : ℕ → ℕ} (hpos : ∀ n, 1 ≤ m n) (hm : Tendsto m atTop atTop) :
    RecurrentChoice L m := by
  intro F
  let H := relabel e
  obtain ⟨r,hr,D,hD,ho⟩ := recurrent_subtype hJ hpos hm (fun n => pull e (F n))
  refine ⟨H.symm ∘ r ∘ H,⟨H.symm.continuous.comp (hr.1.comp H.continuous),
    H.symm.injective.comp (hr.2.1.comp H.injective),?_⟩,D,
    fun n => ⟨(hD n).1,fun x => (hD n).2 (H x)⟩,?_⟩
  · intro x y i
    change r (H x) (e.symm i.1,i.2) = r (H y) (e.symm i.1,i.2) ↔ _
    rw [hr.2.2]
    change x (e (e.symm i.1),i.2) = y (e (e.symm i.1),i.2) ↔ _
    simp
  · intro n y hy x
    obtain ⟨z,hz,hR⟩ := ho n y hy (H x)
    refine ⟨H.symm z,?_,?_⟩
    · have p : sameP (H.symm z) (H.symm (H x)) := fun j => hz (e.symm j)
      rwa [H.symm_apply_apply] at p
    · simp only [comp_apply,H.apply_symm_apply]
      exact hR

def Invariant (F : Field L) : Prop :=
  ∀ x y, sameP x y → ∀ z, (x,z) ∈ F.R ↔ (y,z) ∈ F.R

def Common (L : Type) [Countable L] : Prop :=
  ∀ F : ℕ → Field L, (∀ n, Invariant (F n)) →
    ∃ r, Copy r ∧ ∃ y : ∀ n, (F n).Y, ∀ n x, (r x,y n) ∈ (F n).R

theorem invariant_common (h : RecurrentChoice L (fun n => n+1)) : Common L := by
  intro F hi
  obtain ⟨r,hr,D,hD,ho⟩ := h F
  choose y hy _ using (fun n => (hD n).2 (fun _ _ => false))
  refine ⟨r,hr,y,fun n x => ?_⟩
  obtain ⟨x',hp,hx'⟩ := ho n (y n) (hy n) x
  exact (hi n _ _ ((hr.same x' x).2 hp) _).1 hx'

end InvariantsUniversality.LeastSupports.IdealJumpPortable
