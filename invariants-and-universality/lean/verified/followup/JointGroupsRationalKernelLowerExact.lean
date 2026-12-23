module
public import JointGroupsRationalKernelGuestExact
public import JointGroupsSortedRetainedJointExact

@[expose] public section
open scoped Cardinal Classical
universe u
namespace IU.Root.Ch17.JointGroups
open IU.Root.Packing
noncomputable section

section Decode
variable {P : SortedOperationSignature.{u}} {b : Cardinal.{u}} (H : SortedAddCode P b)
local instance interpQueryReceiverGroup (s : P.sorts) : AddCommGroup (H.carrier s).verts := (H.carrier s).agroup
variable (f : P.Sym) (i : Fin (P.arity f))

abbrev kernelQueryPoints := ∀ k, (H.carrier (P.input f k)).verts

def kernelHostRead (v : kernelQueryPoints H f) : RealAlphabet.{u} :=
  {j | ∃ x : (H.carrier (P.input f i)).verts,
    (primeEnumeration j.down).val • x = v i ∧ H.operate f (Function.update v i x) = 0}

theorem kernelQueryPoints_card (hb : ℵ₀ ≤ b) : Cardinal.mk (kernelQueryPoints H f) ≤ b :=
  (Cardinal.mk_le_of_injective
    (f:=fun v : kernelQueryPoints H f => fun k => (v k).val)
    (fun _ _ h => funext fun k => Subtype.ext (congrFun h k))).trans (slot_card_power hb (P.arity f))

def kernelHostRecordBank (hb : ℵ₀ ≤ b) : SmallSubset RealAlphabet.{u} b :=
  ⟨Set.range (kernelHostRead H f i),Cardinal.mk_range_le.trans (kernelQueryPoints_card H f hb)⟩

variable {a : Cardinal.{u}} (ha : ℵ₀ ≤ a) (hb : ℵ₀ ≤ b) (j : Fin (P.arity f)) (hne : i ≠ j)
variable (S : SmallSubset RealAlphabet.{u} a)

include hne in
theorem kernelHostRecordBank_recovers
    (h : SortedOrdinaryReceives (kernelSortedGuest ha S f i) H) :
    S.val ⊆ (kernelHostRecordBank H f i hb).val := by
  obtain ⟨e,he,hM⟩ := normalizedSortedAdd_readOrdinary (fun _ => guestKernelSpace S)
    (fun _ => markedRational_group_card _ ha S.property) (kernelGuestOp S f i) H h
  intro E hE
  let s : S.val := ⟨E,hE⟩
  let v (k : Fin (P.arity f)) := e (P.input f k) (kernelInputPoint S s 1)
  refine ⟨v,?_⟩
  ext t
  let m := (primeEnumeration t.down).val
  let q := primeReciprocal t.down
  let x := e (P.input f i) (kernelInputPoint S s q)
  let y := e (P.input f j) (kernelInputPoint S s q)
  have hRoot (k : Fin (P.arity f)) :
      m • e (P.input f k) (kernelInputPoint S s q) = v k := by
    rw [← map_nsmul]
    exact congrArg (e (P.input f k)) (kernelInputPoint_root S s t.down)
  have hv : Function.update v i x =
      (fun k => e (P.input f k) (kernelInputPoint S s (if i = k then q else 1))) := by
    funext k
    by_cases hki : k = i
    · subst k
      simp only [Function.update_self,ite_true,x]
    · simp only [Function.update_of_ne hki,ite_eq_right (Ne.symm hki),v]
  have hZ : H.operate f (Function.update v i x) = 0 ↔ t ∈ E := by
    rw [hv,hM]
    exact ⟨fun h => (kernelGuestOp_initial_zero_iff S f i s t).mp
        ((he (P.output f)) (h.trans (map_zero (e (P.output f))).symm)),
      fun h => (congrArg (e (P.output f)) ((kernelGuestOp_initial_zero_iff S f i s t).mpr h)).trans
        (map_zero (e (P.output f)))⟩
  change (∃ z : (H.carrier (P.input f i)).verts, m • z = v i ∧ H.operate f (Function.update v i z) = 0) ↔ _
  refine ⟨fun ⟨z,hz,hzero⟩ => ?_,fun hE => ⟨x,hRoot i,hZ.mpr hE⟩⟩
  exact hZ.mp ((multilinear_equal_roots_two_ports (H.operate f) v hne m
    ((hRoot i).trans hz.symm) y (hRoot j)).trans hzero)
end Decode

theorem joint_interpolation_real_lower {I : Type u} (J : ExceptionIdeal I)
    (P : I → SortedOperationSignature.{u}) {a b : I → Cardinal.{u}}
    (ha : ∀ i, ℵ₀ ≤ a i) (hb : ∀ i, ℵ₀ ≤ b i) (hNonUnary : ∀ i, ∃ f : (P i).Sym, 2 ≤ (P i).arity f)
    (q : Cardinal.{u}) :
    JointCover J (fun i => SortedOrdinaryReceives (S:=P i) (a:=a i) (b:=b i)) q →
    SetCover J (fun _ => RealAlphabet.{u}) a b q := by
  choose f hf using hNonUnary
  let p (i : I) : Fin ((P i).arity (f i)) := ⟨0,by have := hf i; omega⟩
  let r (i : I) : Fin ((P i).arity (f i)) := ⟨1,by have := hf i; omega⟩
  have hpr (i : I) : p i ≠ r i := fun h => by simpa [p,r] using congrArg Fin.val h
  exact joint_cover_of_coding J (fun i S => kernelSortedGuest (ha i) S (f i) (p i))
    (fun i H => kernelHostRecordBank H (f i) (p i) (hb i))
    (fun i S H h => kernelHostRecordBank_recovers H (f i) (p i) (ha i) (hb i) (r i) (hpr i) S h) q

#print axioms joint_interpolation_real_lower
end
end IU.Root.Ch17.JointGroups
