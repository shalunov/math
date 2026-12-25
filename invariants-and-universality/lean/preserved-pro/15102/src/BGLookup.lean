import BGMeasured

/-! Finite charts, restriction to a smaller chart, and the actual central
value of a global word whenever its lower projection is trivial. -/
open Cardinal IU.Root.Packing InvariantsUniversality.KunenBorel InvariantsUniversality.BorelTensors IU.Root.Ch17.JointGroups
open scoped commutatorElement Classical Cardinal
universe u
noncomputable section
namespace InvariantsUniversality.Deletion.EquationalGroups.Blocks

variable {T : Set Law} {n : ℕ} {D : Type} [CommGroup D]
variable (Ω : Set (Profile T n ℵ₀ Labels D))

def lookup (x : F T ℵ₀ Labels) : Option D :=
  if h : ∃ d, letters Ω x = donor Ω d then some h.choose else none

theorem lookup_iff (x : F T ℵ₀ Labels) (d : D) :
    lookup Ω x = some d ↔ letters Ω x = donor Ω d := by
  unfold lookup
  split
  · next h =>
      exact ⟨fun he => (Option.some.inj he) ▸ h.choose_spec,
        fun he => congrArg some (donor_faithful Ω (h.choose_spec.symm.trans he))⟩
  · next h => exact ⟨by simp,fun he => (h ⟨d,he⟩).elim⟩

theorem lookup_lower (x : F T ℵ₀ Labels) : lookup Ω x ≠ none ↔ lower Ω x = 1 := by
  constructor
  · intro h
    cases he : lookup Ω x with
    | none => contradiction
    | some d =>
      exact (lower_ker Ω x).mpr ⟨_,(equal_donor Ω).mp ((lookup_iff Ω _ _).mp he)⟩
  · intro h
    obtain ⟨d,hd⟩ := (lower_ker Ω _).mp h
    rw [(lookup_iff Ω x d⁻¹).mpr ((equal_donor Ω).mpr (by rwa [inv_inv]))]
    simp

theorem expand_all (T : Set Law) (x : F T ℵ₀ Labels) :
    ∃ (m : ℕ) (v : Fin m → Labels), ∃ w, expand T ℵ₀ v w = x := by
  let _ : DecidableEq Labels := fun _ _ => Classical.propDecidable _
  obtain ⟨s,hs⟩ := (cuts T ℵ₀ Labels).boundedSupport x
  by_cases h : 0 < s.card
  · obtain ⟨v,hv⟩ := tuple_of_support s h (Nat.le_succ _)
    refine ⟨_,v,expand_onto T ℵ₀ v ?_⟩
    rw [hv]
    exact hs
  · have he : s = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_not_pos h)
    subst s
    have hx := hs.symm.trans ((cuts T ℵ₀ Labels).cutEmpty x)
    exact ⟨0,Fin.elim0,1,(map_one _).trans hx.symm⟩

theorem expand_mask (T : Set Law) {m l : ℕ} (s : Set Labels)
    (v : Fin m → Labels) (w : Fin l → Labels) (h : Set.range v ∩ s ⊆ Set.range w)
    (x : Local T ℵ₀ m) :
    ∃ y, expand T ℵ₀ w y = mask T ℵ₀ s (expand T ℵ₀ v x) := by
  have hw (j : Fin m) (b : v j ∈ s) : ∃ i, w i = v j := h ⟨⟨_,rfl⟩,b⟩
  let a : Fin m × Slot ℵ₀ → Local T ℵ₀ l := fun j =>
    if b : v j.1 ∈ s then markedGenerator T _ ((hw j.1 b).choose,j.2) else 1
  let f := liftMarking T (relativelyFree_models T _) a
  have he : (expand T ℵ₀ w).comp f = (mask T ℵ₀ s).comp (expand T ℵ₀ v) := by
    apply relativelyFree_ext
    intro j
    by_cases b : v j.1 ∈ s
    · simp [f,a,expand,liftMarking_gen,mask_gen,b,(hw j.1 b).choose_spec]
    · simp [f,a,expand,liftMarking_gen,mask_gen,b]
  exact ⟨f x,DFunLike.congr_fun he x⟩

theorem expand_fixed (T : Set Law) {l : ℕ} (w : Fin l → Labels) (y : Local T ℵ₀ l) :
    mask T ℵ₀ (Set.range w) (expand T ℵ₀ w y) = expand T ℵ₀ w y := by
  apply DFunLike.congr_fun (f:=(mask T ℵ₀ (Set.range w)).comp (expand T ℵ₀ w))
  apply relativelyFree_ext
  intro j
  rw [MonoidHom.comp_apply,expand,liftMarking_gen,mask_gen]
  exact ite_eq_left ⟨_,rfl⟩

theorem lower_mask {m l : ℕ} (v : Fin m → Labels) (w : Fin l → Labels)
    (x : Local T ℵ₀ m) (y : Local T ℵ₀ l)
    (h : lower Ω (expand T ℵ₀ v x) = lower Ω (expand T ℵ₀ w y)) :
    lower Ω (mask T ℵ₀ (Set.range w) (expand T ℵ₀ v x)) = lower Ω (expand T ℵ₀ w y) := by
  have h0 : expand T ℵ₀ v x / expand T ℵ₀ w y ∈ (lower Ω).ker := by
    rw [MonoidHom.mem_ker,map_div,div_eq_one,h]
  obtain ⟨d,hd⟩ := (lower_ker Ω _).mp h0
  have he := (lower_ker Ω _).mpr (relations_mask Ω hd (Set.range w))
  rwa [map_div,expand_fixed,MonoidHom.mem_ker,map_div,div_eq_one] at he

#print axioms lookup_iff
#print axioms lookup_lower
#print axioms expand_all
#print axioms expand_mask
#print axioms lower_mask
end InvariantsUniversality.Deletion.EquationalGroups.Blocks
end

