import IU1581G2ReplayPhysicalExact
import Mathlib.Algebra.Group.Units.Hom
import Mathlib.Data.Fintype.Card
import IU1581PureFiniteTensor

set_option autoImplicit false

section

section

open scoped BigOperators TensorProduct InvariantsUniversality.LastLayer1581.IntegralPathUnitization

noncomputable section

namespace InvariantsUniversality.LastLayer1581

universe u v w

section IntervalMaps

variable (X Y : ℕ → Type u) [∀ n, AddCommGroup (X n)] [∀ n, AddCommGroup (Y n)]
variable (f : ∀ n, X n →ₗ[ℤ] Y n)

def intervalMap (i j : ℕ) : IntervalTensor X i j →ₗ[ℤ] IntervalTensor Y i j :=
  PiTensorProduct.map (fun p : Segment i j => f p.val)

theorem intervalMap_tprod {i j : ℕ} (x : ∀ p : Segment i j, X p.val) :
    intervalMap X Y f i j (PiTensorProduct.tprod ℤ x) =
      PiTensorProduct.tprod ℤ (fun p => f p.val (x p)) :=
  PiTensorProduct.map_tprod _ _

theorem intervalMap_concat {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k)
    (x : IntervalTensor X i j) (y : IntervalTensor X j k) :
    intervalMap X Y f i k (intervalConcat X hij hjk x y) =
      intervalConcat Y hij hjk (intervalMap X Y f i j x) (intervalMap X Y f j k y) := by
  induction x using PiTensorProduct.induction_on with
  | add a b ha hb => simp only [intervalConcat_add_left,map_add,ha,hb]
  | smul_tprod m a =>
      simp only [intervalConcat_smul_left,map_smul]
      congr 1
      induction y using PiTensorProduct.induction_on with
      | add b c hb hc => simp only [intervalConcat_add_right,map_add,hb,hc]
      | smul_tprod n b =>
          simp only [intervalConcat_smul_right,map_smul]
          congr 1
          simp only [intervalConcat_tprod,intervalMap_tprod]
          apply congrArg (PiTensorProduct.tprod ℤ)
          funext p
          by_cases hp : p.val < j
          · simp only [dite_eq_left hp]
          · simp only [dite_eq_right hp]

end IntervalMaps

section ActualRingMap

variable (X Y : ℕ → Type u) [∀ n, AddCommGroup (X n)] [∀ n, AddCommGroup (Y n)]
variable (f : ∀ n, X n →ₗ[ℤ] Y n)
variable {r : ℕ} (hr : 0 < r)

def rawPathMap : RawPath X r →ₗ[ℤ] RawPath Y r where
  toFun x p := intervalMap X Y f p.lo.val p.hi.val (x p)
  map_add' x y := funext fun p => map_add (intervalMap X Y f p.lo.val p.hi.val) (x p) (y p)
  map_smul' m x := funext fun p => map_smul (intervalMap X Y f p.lo.val p.hi.val) m (x p)

theorem rawPathMap_mul (x y : RawPath X r) :
    rawPathMap X Y f (pathMul x y) = pathMul (rawPathMap X Y f x) (rawPathMap X Y f y) := by
  funext p
  change intervalMap X Y f p.lo.val p.hi.val (∑ j : Fin (r+1), pathTerm x y p j) =
    ∑ j : Fin (r+1), pathTerm (rawPathMap X Y f x) (rawPathMap X Y f y) p j
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : p.lo < j ∧ j < p.hi
  · simp only [pathTerm,dite_eq_left h]
    exact intervalMap_concat X Y f h.1.le h.2.le _ _
  · simp only [pathTerm,dite_eq_right h,map_zero]

theorem rawPathMap_topRead (x : RawPath X r) :
    topRead Y hr (rawPathMap X Y f x) = intervalMap X Y f 0 r (topRead X hr x) := rfl

theorem rawPathMap_topInsert (z : IntervalTensor X 0 r) :
    rawPathMap X Y f (topInsert X hr z) = topInsert Y hr (intervalMap X Y f 0 r z) := by
  funext p
  change intervalMap X Y f p.lo.val p.hi.val (topInsert X hr z p) = _
  by_cases hp : p = topSlot hr
  · subst p
    change intervalMap X Y f 0 r (topRead X hr (topInsert X hr z)) =
      topRead Y hr (topInsert Y hr (intervalMap X Y f 0 r z))
    rw [topRead_topInsert, topRead_topInsert]
  · rw [topInsert_zero_else X hr z hp, topInsert_zero_else Y hr _ hp, map_zero]

theorem rawPathMap_erase (z : RawPath X r) :
    rawPathMap X Y f (eraseTop X hr z) = eraseTop Y hr (rawPathMap X Y f z) := by
  change rawPathMap X Y f (z - topInsert X hr (topRead X hr z)) =
    rawPathMap X Y f z - topInsert Y hr (topRead Y hr (rawPathMap X Y f z))
  rw [map_sub, rawPathMap_topInsert, rawPathMap_topRead]

def properPathMap : Proper X hr →ₗ[ℤ] Proper Y hr :=
  ((rawPathMap X Y f).comp (Proper X hr).subtype).codRestrict (Proper Y hr) (fun x => by
    have hz : topRead X hr x.val = 0 := LinearMap.mem_ker.mp x.property
    apply LinearMap.mem_ker.mpr
    change topRead Y hr (rawPathMap X Y f x.val) = 0
    rw [rawPathMap_topRead, hz, map_zero])

variable {C : Type v} {D : Type w} [AddCommGroup C] [AddCommGroup D]
variable (out : C →ₗ[ℤ] D)

def contractedPathMap : Contracted (C:=C) X hr →ₗ[ℤ] Contracted (C:=D) Y hr :=
  ((properPathMap X Y f hr).comp (LinearMap.fst ℤ _ _)).prod (out.comp (LinearMap.snd ℤ _ _))

variable (a : MultilinearMap ℤ (fun p : Segment 0 r => X p.val) C)
variable (b : MultilinearMap ℤ (fun p : Segment 0 r => Y p.val) D)
variable (h : ∀ x, b (fun p => f p.val (x p)) = out (a x))

include h in
theorem terminalContract_transport :
    (terminalContract Y r b).comp (intervalMap X Y f 0 r) = out.comp (terminalContract X r a) := by
  apply PiTensorProduct.ext
  ext x
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply,
    intervalMap_tprod, terminalContract_reads]
  exact h x

include h in
theorem contractedPathMap_write (z : RawPath X r) :
    contractedPathMap X Y f hr out (contractWrite X hr (terminalContract X r a) z) =
      contractWrite Y hr (terminalContract Y r b) (rawPathMap X Y f z) := by
  apply Prod.ext
  · apply Subtype.ext
    exact rawPathMap_erase X Y f hr z
  · change out (terminalContract X r a (topRead X hr z)) =
      terminalContract Y r b (topRead Y hr (rawPathMap X Y f z))
    rw [rawPathMap_topRead]
    exact (DFunLike.congr_fun (terminalContract_transport X Y f out a b h) (topRead X hr z)).symm

include h in
theorem contractedPathMap_mul (x y : Contracted (C:=C) X hr) :
    contractedPathMap X Y f hr out (contractedMul X hr (terminalContract X r a) x y) =
      contractedMul Y hr (terminalContract Y r b)
        (contractedPathMap X Y f hr out x) (contractedPathMap X Y f hr out y) := by
  change contractedPathMap X Y f hr out
      (contractWrite X hr (terminalContract X r a) (pathMul x.1.val y.1.val)) =
    contractWrite Y hr (terminalContract Y r b)
      (pathMul (rawPathMap X Y f x.1.val) (rawPathMap X Y f y.1.val))
  rw [contractedPathMap_write X Y f hr out a b h, rawPathMap_mul]

def actualPathRingHom :
    let _ : NonUnitalRing (Contracted (C:=C) X hr) := contractedRing X hr (terminalContract X r a)
    let _ : NonUnitalRing (Contracted (C:=D) Y hr) := contractedRing Y hr (terminalContract Y r b)
    Contracted (C:=C) X hr →ₙ+* Contracted (C:=D) Y hr := by
  letI : NonUnitalRing (Contracted (C:=C) X hr) := contractedRing X hr (terminalContract X r a)
  letI : NonUnitalRing (Contracted (C:=D) Y hr) := contractedRing Y hr (terminalContract Y r b)
  exact { toAddMonoidHom := (contractedPathMap X Y f hr out).toAddMonoidHom
          map_mul' := contractedPathMap_mul X Y f hr out a b h }

end ActualRingMap

section ActualGroupMap

variable {A : Type v} {B : Type w} [NonUnitalRing A] [NonUnitalRing B]

def pathUnitizationMap (f : A →ₙ+* B) : U A →+* U B where
  toFun x := Unitization.mk (x.fst,f x.snd)
  map_zero' := Unitization.ext rfl (map_zero f)
  map_one' := Unitization.ext rfl (map_zero f)
  map_add' x y := by
    apply Unitization.ext
    · rfl
    · change f (x.snd+y.snd) = f x.snd+f y.snd
      rw [map_add]
  map_mul' x y := by
    apply Unitization.ext
    · rfl
    · change f (x.fst • y.snd + y.fst • x.snd + x.snd*y.snd) =
        x.fst • f y.snd + y.fst • f x.snd + f x.snd*f y.snd
      rw [map_add,map_add,map_zsmul,map_zsmul,map_mul]

def actualOnePlusMap (f : A →ₙ+* B) : OnePlus A →* OnePlus B :=
  (((Units.map (pathUnitizationMap f).toMonoidHom).comp (onePlusGroup A).subtype)).codRestrict
    (onePlusGroup B) (fun u => by
      change augment B (Units.map (pathUnitizationMap f).toMonoidHom u.val) = 1
      apply Units.ext
      exact onePlus_fst u)

end ActualGroupMap


end InvariantsUniversality.LastLayer1581
end

end
end

section

open scoped BigOperators TensorProduct InvariantsUniversality.LastLayer1581.IntegralPathUnitization

noncomputable section

namespace InvariantsUniversality.LastLayer1581

open IU.Root.Ch17.JointGroups

universe u v w

section IntervalMaps

variable (X Y : ℕ → Type u) [∀ n, AddCommGroup (X n)] [∀ n, AddCommGroup (Y n)]
variable (f : ∀ n, X n →ₗ[ℤ] Y n)

theorem intervalMap_injective (i j : ℕ)
    (hf : ∀ n < j, PureAddEmbedding (f n).toAddMonoidHom) : Function.Injective (intervalMap X Y f i j) := by
  let _ : Finite (Segment i j) :=
    Finite.of_injective (fun p : Segment i j => (⟨p.val,p.property.2⟩ : Fin j))
      (fun _ _ h => Subtype.ext (congrArg Fin.val h))
  let _ : Fintype (Segment i j) := Fintype.ofFinite _
  exact pure_finite_pi_tensor_injective _ (fun p => hf p.val p.property.2)

end IntervalMaps

section ActualRingMap

variable (X Y : ℕ → Type u) [∀ n, AddCommGroup (X n)] [∀ n, AddCommGroup (Y n)]
variable (f : ∀ n, X n →ₗ[ℤ] Y n)
variable {r : ℕ} (hr : 0 < r)

theorem rawPathMap_injective (hf : ∀ n < r, PureAddEmbedding (f n).toAddMonoidHom) :
    Function.Injective (rawPathMap X Y f (r:=r)) := by
  intro x y h
  funext p
  exact intervalMap_injective X Y f _ _
    (fun n hn => hf n (Nat.lt_of_lt_of_le hn (Nat.le_of_lt_succ p.hi.isLt))) (congrFun h p)

variable {C : Type v} {D : Type w} [AddCommGroup C] [AddCommGroup D]
variable (out : C →ₗ[ℤ] D)

theorem contractedPathMap_injective (hf : ∀ n < r, PureAddEmbedding (f n).toAddMonoidHom)
    (hout : Function.Injective out) : Function.Injective (contractedPathMap X Y f hr out) := by
  intro x y h
  apply Prod.ext
  · apply Subtype.ext
    apply rawPathMap_injective X Y f hf
    exact congrArg (fun z : Contracted (C:=D) Y hr => z.1.val) h
  · apply hout
    exact congrArg Prod.snd h

end ActualRingMap

section ActualGroupMap

variable {A : Type v} {B : Type w} [NonUnitalRing A] [NonUnitalRing B]

local instance (R : Type*) [NonUnitalRing R] : IsScalarTower ℤ R R where
  smul_assoc z a b := by
    change (z • a) * b = z • (a * b)
    exact map_zsmul (AddMonoidHom.mulRight b) z a

local instance (R : Type*) [NonUnitalRing R] : SMulCommClass ℤ R R where
  smul_comm z a b := by
    change (z • (a * b)) = a * (z • b)
    exact (map_zsmul (AddMonoidHom.mulLeft a) z b).symm

theorem pathUnitizationMap_injective (f : A →ₙ+* B) (hf : Function.Injective f) :
    Function.Injective (pathUnitizationMap f) := by
  intro x y h
  apply Unitization.ext
  · exact congrArg (fun z : U B => z.fst) h
  · exact hf (congrArg (fun z : U B => z.snd) h)

theorem actualOnePlusMap_injective (f : A →ₙ+* B) (hf : Function.Injective f) :
    Function.Injective (actualOnePlusMap f) := by
  intro x y h
  apply Subtype.ext
  apply Units.map_injective (pathUnitizationMap_injective f hf)
  exact congrArg Subtype.val h

end ActualGroupMap

section ActualTensorGroupMap

variable (X Y : ℕ → Type u) [∀ n, AddCommGroup (X n)] [∀ n, AddCommGroup (Y n)]
variable (f : ∀ n, X n →ₗ[ℤ] Y n) {r : ℕ} (hr : 0 < r)
variable {C : Type v} {D : Type w} [AddCommGroup C] [AddCommGroup D]
variable (out : C →ₗ[ℤ] D)
variable (a : MultilinearMap ℤ (fun p : Segment 0 r => X p.val) C)
variable (b : MultilinearMap ℤ (fun p : Segment 0 r => Y p.val) D)
variable (h : ∀ x, b (fun p => f p.val (x p)) = out (a x))

include h in
/-- The printed upper-arm transport: pure input embeddings and an injective output embedding of
the actual integral tensor induce an injection of the actual unmarked 1+J(a) groups. -/
theorem actualTensorGroup_embeds (hf : ∀ n < r, PureAddEmbedding (f n).toAddMonoidHom)
    (hout : Function.Injective out) :
    let _ : NonUnitalRing (Contracted (C:=C) X hr) := contractedRing X hr (terminalContract X r a)
    let _ : NonUnitalRing (Contracted (C:=D) Y hr) := contractedRing Y hr (terminalContract Y r b)
    ∃ F : OnePlus (Contracted (C:=C) X hr) →* OnePlus (Contracted (C:=D) Y hr),
      Function.Injective F := by
  let _ : NonUnitalRing (Contracted (C:=C) X hr) := contractedRing X hr (terminalContract X r a)
  let _ : NonUnitalRing (Contracted (C:=D) Y hr) := contractedRing Y hr (terminalContract Y r b)
  let F := actualPathRingHom X Y f hr out a b h
  exact ⟨actualOnePlusMap F,actualOnePlusMap_injective F
    (contractedPathMap_injective X Y f hr out hf hout)⟩

end ActualTensorGroupMap


end InvariantsUniversality.LastLayer1581

end
end

#print axioms InvariantsUniversality.LastLayer1581.actualTensorGroup_embeds
