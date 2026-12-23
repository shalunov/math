module
public import JointGroupsRationalMarkedQueryExact
public import JointGroupsSortedAddNormalizeExact

@[expose] public section
open scoped Cardinal Classical BigOperators
universe u
namespace IU.Root.Ch17.JointGroups
open IU.Root.Packing
noncomputable section

theorem normalizedSortedAdd_readOrdinary {P : SortedOperationSignature.{u}} {a b : Cardinal.{u}}
    (X : P.sorts → Type u) [∀ s, AddCommGroup (X s)] (hX : ∀ s, Cardinal.mk (X s) ≤ a)
    (T : ∀ f : P.Sym, MultilinearMap ℤ (fun i => X (P.input f i)) (X (P.output f)))
    (H : SortedAddCode P b) (h : SortedOrdinaryReceives (normalizedSortedAdd X hX T) H) :
    letI : ∀ s, AddCommGroup (H.carrier s).verts := fun s => (H.carrier s).agroup
    ∃ (e : ∀ s, X s →ₗ[ℤ] (H.carrier s).verts), (∀ s, Function.Injective (e s)) ∧
      ∀ f v, H.operate f (fun i => e (P.input f i) (v i)) = e (P.output f) (T f v) := by
  let : ∀ s, AddCommGroup (H.carrier s).verts := fun s => (H.carrier s).agroup
  let : ∀ s, AddCommGroup (normalAnyAb (hX s)).verts := fun s => (normalAnyAb _).agroup
  let : ∀ s, AddCommGroup ((normalizedSortedAdd X hX T).carrier s).verts :=
    fun s => ((normalizedSortedAdd X hX T).carrier s).agroup
  obtain ⟨e,he,hM⟩ := h
  let F (s : P.sorts) := (e s).comp (normLinear (hX s)).toLinearMap
  refine ⟨F,fun s => (he s).comp ((normLinear (hX s)).injective),fun f v => ?_⟩
  have H₀ := hM f (fun i => normLinear (hX (P.input f i)) (v i))
  change H.operate f (fun i => F (P.input f i) (v i)) = F (P.output f) (T f
    (fun i => (normLinear (hX (P.input f i))).symm (normLinear (hX (P.input f i)) (v i)))) at H₀
  simpa only [LinearEquiv.symm_apply_apply] using H₀

section KernelGuest
variable {P : SortedOperationSignature.{u}} {a : Cardinal.{u}} (ha : ℵ₀ ≤ a)
variable (S : SmallSubset RealAlphabet.{u} a) (f : P.Sym) (i : Fin (P.arity f))

abbrev guestKernelSpace := MarkedKernelGroup (fun p : S.val => rationalMarkedKernel p.val)

def kernelGuestOp (g : P.Sym) :
    MultilinearMap ℤ (fun _ : Fin (P.arity g) => guestKernelSpace S) (guestKernelSpace S) :=
  if h : f = g then h ▸ markedKernelMultilinear (fun p : S.val => rationalMarkedKernel p.val) i else 0

theorem kernelGuestOp_at :
    kernelGuestOp S f i f = markedKernelMultilinear (fun p : S.val => rationalMarkedKernel p.val) i := by
  simp [kernelGuestOp]

def kernelSortedGuest : SortedAddCode P a :=
  normalizedSortedAdd (fun _ => guestKernelSpace S) (fun _ => markedRational_group_card _ ha S.property)
    (kernelGuestOp S f i)

def kernelInputPoint (p : S.val) (q : ℚ) : guestKernelSpace S :=
  markedKernelInput (fun p : S.val => rationalMarkedKernel p.val) p q

theorem kernelInputPoint_root (p : S.val) (j : ℕ) :
    (primeEnumeration j).val • kernelInputPoint S p (primeReciprocal j) = kernelInputPoint S p 1 := by
  rw [kernelInputPoint,markedKernelInput_mul,rational_reciprocal_root]
  rfl

theorem kernelGuestOp_initial_zero_iff (p : S.val) (j : ULift.{u} ℕ) :
    kernelGuestOp S f i f (fun k => kernelInputPoint S p (if i = k then primeReciprocal j.down else 1)) = 0
      ↔ j ∈ p.val := by
  rw [kernelGuestOp_at]
  change markedKernelMultilinear (fun p : S.val => rationalMarkedKernel p.val) i
    (fun k => markedKernelInput _ p _) = 0 ↔ _
  rw [markedKernelMultilinear_at]
  have hh : (∏ k : Fin (P.arity f), (if i = k then primeReciprocal j.down else 1)) =
      primeReciprocal j.down := by
    rw [Finset.prod_eq_single i]
    · simp
    · intro k _ hk
      simp [Ne.symm hk]
    · simp
  rw [hh]
  change ((0,markedKernelMap (fun p : S.val => rationalMarkedKernel p.val)
    (Finsupp.single p (primeReciprocal j.down))) : guestKernelSpace S) = (0,0) ↔ _
  exact ⟨fun h => (primeReciprocal_mem_kernel_iff p.val j).mp ((markedKernel_single_zero _ p _).mp (congrArg Prod.snd h)),
    fun h => Prod.ext rfl ((markedKernel_single_zero _ p _).mpr ((primeReciprocal_mem_kernel_iff p.val j).mpr h))⟩
end KernelGuest

#print axioms kernelGuestOp_initial_zero_iff
end
end IU.Root.Ch17.JointGroups
