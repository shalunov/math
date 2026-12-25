import BGGuard
open Cardinal IU.Root.Packing InvariantsUniversality.KunenBorel InvariantsUniversality.BorelTensors IU.Root.Ch17.JointGroups
open scoped commutatorElement Classical Cardinal
universe u
noncomputable section
namespace InvariantsUniversality.Deletion.EquationalGroups.Blocks

variable {D : Type} [CommGroup D] {T : Set Law} {n : ℕ}
variable (H : (Fin (n+1) → Labels) → Palette T ℵ₀ (n+1) D)

def Guard (v : Fin (n+1) → Labels) : Prop :=
  Correct (H v) ∧
  (∀ x ∈ centralLayer (Local T ℵ₀ (n+1)) n, H v x ≠ none) ∧
  (∀ S : Finset (Fin (n+1)), (∀ i j, v i = v j → i ∈ S → j ∈ S) →
    ∀ x, H v x ≠ none → H v (mask T ℵ₀ (S : Set _) x) ≠ none) ∧
  (∀ u : Fin (n+1) → Fin (n+1), ∀ x, H v (expand T ℵ₀ u x) = H (v ∘ u) x)

variable (T)

theorem mask_expand {m : ℕ} (A : Set Labels) (v : Fin m → Labels)
    (x : Local T ℵ₀ m) :
    mask T ℵ₀ A (expand T ℵ₀ v x) = expand T ℵ₀ v (mask T ℵ₀ (v ⁻¹' A) x) := by
  apply DFunLike.congr_fun (f := (mask T ℵ₀ A).comp (expand T ℵ₀ v))
    (g := (expand T ℵ₀ v).comp (mask T ℵ₀ (v ⁻¹' A)))
  apply relativelyFree_ext
  intro j
  by_cases h : v j.1 ∈ A <;> simp [expand,liftMarking_gen,mask_gen,h]

theorem expand_comp {m k : ℕ} {Y : Type} (v : Fin m → Y) (u : Fin k → Fin m)
    (x : Local T ℵ₀ k) :
    expand T ℵ₀ v (expand T ℵ₀ u x) = expand T ℵ₀ (v ∘ u) x := by
  apply DFunLike.congr_fun (f := (expand T ℵ₀ v).comp (expand T ℵ₀ u))
  apply relativelyFree_ext
  intro j
  simp [expand,liftMarking_gen]

def collapse (v : Fin (n+1) → Labels) : F T ℵ₀ Labels →* Local T ℵ₀ (n+1) :=
  liftMarking T (relativelyFree_models T _) (fun j =>
    if j.1 ∈ Set.range v then markedGenerator T _ (Function.invFun v j.1,j.2) else 1)

theorem collapse_mask (v : Fin (n+1) → Labels) (A : Set Labels) (x : F T ℵ₀ Labels) :
    collapse T v (mask T ℵ₀ A x) = mask T ℵ₀ (v ⁻¹' A) (collapse T v x) := by
  apply DFunLike.congr_fun (f := (collapse T v).comp (mask T ℵ₀ A))
    (g := (mask T ℵ₀ (v ⁻¹' A)).comp (collapse T v))
  apply relativelyFree_ext
  intro j
  by_cases h : j.1 ∈ Set.range v
  · by_cases b : j.1 ∈ A <;>
      simp [-Set.mem_range,collapse,liftMarking_gen,mask_gen,h,b,Function.invFun_eq h]
  · by_cases b : j.1 ∈ A <;> simp [-Set.mem_range,collapse,liftMarking_gen,mask_gen,h,b]

theorem collapse_expand (v u : Fin (n+1) → Labels) (hu : Set.range u ⊆ Set.range v)
    (x : Local T ℵ₀ (n+1)) :
    collapse T v (expand T ℵ₀ u x) = expand T ℵ₀ (Function.invFun v ∘ u) x := by
  apply DFunLike.congr_fun (f := (collapse T v).comp (expand T ℵ₀ u))
  apply relativelyFree_ext
  intro j
  have h : u j.1 ∈ Set.range v := hu ⟨_,rfl⟩
  simp [-Set.mem_range,collapse,expand,liftMarking_gen,h]

variable {T}
theorem guard_iff (v : Fin (n+1) → Labels) :
    Guard H v ↔ ∃ P ∈ readers T ℵ₀ H, Set.range v ⊆ P.A := by
  constructor
  · rintro ⟨h,hL,hI,hU⟩
    let f := collapse T v
    have hf : ∀ x, (H v ∘ f) (mask T ℵ₀ (Set.range v) x / x) = some 1 := by
      intro x
      have e : f.comp (mask T ℵ₀ (Set.range v)) = f := by
        apply relativelyFree_ext
        intro j
        by_cases b : j.1 ∈ Set.range v <;> simp [-Set.mem_range,f,collapse,mask_gen,liftMarking_gen,b]
      have he : f (mask T ℵ₀ (Set.range v) x) = f x := DFunLike.congr_fun e x
      rw [Function.comp_apply,map_div,he,div_self',h.one]
    have hi (S : Finset Labels) (x : F T ℵ₀ Labels) (hx : (H v ∘ f) x ≠ none) :
        (H v ∘ f) (mask T ℵ₀ (S : Set Labels) x) ≠ none := by
      let A := Finset.univ.filter (fun i => v i ∈ S)
      have ha : v ⁻¹' (S : Set Labels) = (A : Set _) := by ext; simp [A]
      unfold f
      rw [Function.comp_apply,collapse_mask,ha]
      exact hI A (fun i j he => by simp [A,he]) _ hx
    obtain ⟨P,hA,hr⟩ := profile_of_correct _ (h.comap f) _ hf
      (fun x hx => hL _ (centralLayer_map_le f n ⟨x,hx,rfl⟩)) hi
    refine ⟨P,?_,hA.ge⟩
    intro u hu x
    rw [hr,Function.comp_apply,show f = collapse T v from rfl,
      collapse_expand T v u (hu.trans hA.le),hU]
    have e : v ∘ (Function.invFun v ∘ u) = u :=
      funext fun i => Function.invFun_eq (show u i ∈ Set.range v from hA.le (hu ⟨_,rfl⟩))
    rw [e]
  · rintro ⟨P,hP,hA⟩
    have hr : H v = P.raw ∘ expand T ℵ₀ v := funext fun w => (hP v hA w).symm
    refine ⟨hr ▸ P.raw_correct.comap _,?_,?_,?_⟩
    · intro x hx
      rw [hr,Function.comp_apply,P.raw_mem]
      exact P.last (centralLayer_map_le _ n ⟨_,hx,rfl⟩)
    · intro S hS x hx
      have hs : v ⁻¹' (↑(S.image v) : Set Labels) = (S : Set _) := by
        ext i
        simp only [Set.mem_preimage,Finset.mem_coe,Finset.mem_image]
        exact ⟨fun ⟨j,hj,e⟩ => hS j i e hj,fun hi => ⟨i,hi,rfl⟩⟩
      rw [hr,Function.comp_apply,P.raw_mem] at hx ⊢
      rw [←hs,←mask_expand]
      exact P.invariant _ _ hx
    · intro u x
      have sub : Set.range (v ∘ u) ⊆ P.A := fun _ ⟨i,hi⟩ => hA ⟨u i,hi⟩
      rw [hr,Function.comp_apply,expand_comp,hP _ sub]

#print axioms guard_iff
end InvariantsUniversality.Deletion.EquationalGroups.Blocks
end

