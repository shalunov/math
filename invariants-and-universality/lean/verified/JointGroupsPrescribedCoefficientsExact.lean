module
public import JointGroupsFixedColorStageExact

@[expose] public section
open scoped Cardinal Classical
universe u
namespace IU.Root.Ch17.JointGroups
open IU.Root.Packing
noncomputable section

section Upper
variable {r : ℕ} {a b : Cardinal.{u}} {C : Type u} [AddCommGroup C]
variable (A : FixedColorTensor r a C)
local instance fixedColorActualAxisGroup (i : Fin r) : AddCommGroup (A.axis i).verts := (A.axis i).agroup

theorem fixedColor_request_from_array (ha : ℵ₀ ≤ a) (hab : a ≤ b) (R : SequenceQuotient C →+ C)
    (hR : ∀ z, R (sequenceDiagonal C z) = z) :
    ∃ G : Array r a C, ∀ H : Array r b C, ArrayReceives G H →
      FixedColorReceives A (paintedFixedColor (ha.trans hab) H R) := by
  have hS (i : Fin r) : ∃ S : AdditiveStages ((A.axis i).verts),
      Nonempty (StageCyclicPresentation ((A.axis i).verts) S a) :=
    abelian_has_cyclic_stages ha (abBounded_size (A.axis i))
  choose S hP using hS
  let Q (i : Fin r) := Classical.choice (hP i)
  refine ⟨paintedArrayRequest Q ha A.tensor,fun H h => ?_⟩
  obtain ⟨l,hl⟩ := h
  let e (i : Fin r) (n : ℕ) := paintEmbedAt (Q i) ha hab (l i) n
  have hsplit (i : Fin r) (n : ℕ) : ∃ R' : CyclicUniformBank b →+ (S i).level n,
      Function.LeftInverse R' (e i n) :=
    paintEmbedAt_split (Q i) ha hab (l i) n
  choose R' hR' using hsplit
  refine ⟨fun i => ((S i).seqEmbedding (e i)).toIntLinearMap,
    fun i => (S i).seqEmbedding_pure (e i) (R' i) (hR' i),fun x => ?_⟩
  change paintedFixedColor (ha.trans hab) H R (fun i => sequenceMk ((S i).threadValue (e i) (x i))) =
    A.tensor x
  apply paintedFixedColor_on _ _ _ _ _ hR
  obtain ⟨N,hN⟩ := stage_tuple_eventual S x
  refine ⟨N,fun k hk => ?_⟩
  let z (i : Fin r) : (S i).level k := ⟨x i,hN k hk i⟩
  have hZ : (fun i => (S i).threadValue (e i) (x i) k) = (fun i => e i k (z i)) :=
    funext (fun i => (S i).threadValue_in (e i) (x i) k (hN k hk i))
  rw [hZ]
  exact paintedBank_matches_stages Q ha hab A.tensor H l hl k z
end Upper

theorem fixedColor_covers_iff {r : ℕ} {a b : Cardinal.{u}} {C : Type u} [AddCommGroup C]
    (ha : ℵ₀ ≤ a) (hab : a ≤ b) (hpow : b ^ ℵ₀ = b)
    (hC : PureInjectiveIn.{u,u} C) (q : Cardinal.{u}) :
    FixedColorCover r a b C q ↔ ArrayCover r a b C q := by
  obtain ⟨R,hR⟩ := hC C (SequenceQuotient C) (sequenceDiagonal C) sequenceDiagonal_pure (AddMonoidHom.id _)
  choose ask hAsk using fun A => fixedColor_request_from_array A ha hab R hR
  exact ⟨cofinalAt_of_coding (colorTableGuest ha) (fixedColorArrayReader (ha.trans hab) hpow)
      (fun P H => fixedColorArrayReader_recovers ha hab hpow P H) q,
    cofinalAt_of_coding ask (paintedFixedColor (ha.trans hab) · R) hAsk q⟩

theorem unary_array_one_fixed_color {a b : Cardinal.{u}} {C : Type u} [AddCommGroup C]
    (hC : Cardinal.mk C ≤ b) : ArrayCover 1 a b C 1 := by
  let e := toOrdinalSlots hC
  let d := Function.invFun e
  let H : Array 1 b C := fun x => d (x 0)
  refine ⟨{H},by simp,fun A => ⟨H,Set.mem_singleton _,?_⟩⟩
  refine ⟨fun _ x => e (A (fun _ => x)),fun x => ?_⟩
  change d (e (A (fun _ => x 0))) = A x
  exact (Function.leftInverse_invFun e.injective _).trans
    (congrArg A (funext (fun i => by fin_cases i; rfl)))

/-- Prescribed coefficients (15.3.3, uni:prescribed). H is the
actual common group, C is fixed pointwise, and all inputs
embed purely. The unary assertion includes the zero group. -/
theorem prescribed_coefficients {a b : Cardinal.{u}} {C : Type u} [AddCommGroup C]
    (ha : ℵ₀ ≤ a) (hab : a ≤ b) (hpow : b ^ ℵ₀ = b)
    (hC : PureInjectiveIn.{u,u} C) (hsize : Cardinal.mk C ≤ b) :
    (∀ r : ℕ, 2 ≤ r → (2 : Cardinal.{u}) ≤ Cardinal.mk C →
      sInf {q | FixedColorCover r a b C q} = ArrayNumber r a b C) ∧
    ∃ H : FixedColorHost 1 b C, ∀ A : FixedColorTensor 1 a C, FixedColorReceives A H := by
  constructor
  · intro r _ _
    exact congrArg sInf (Set.ext fun q => fixedColor_covers_iff ha hab hpow hC q)
  · have hU := (fixedColor_covers_iff (r:=1) ha hab hpow hC 1).mpr
      (unary_array_one_fixed_color (a:=a) hsize)
    obtain ⟨Z,hZ,cover⟩ := hU
    let T : FixedColorTensor 1 a C :=
      colorTableGuest ha (fun _ => 0)
    obtain ⟨H,hH,_⟩ := cover T
    have hsingle : Cardinal.mk Z ≤ 1 := hZ
    have hEq {U V : Z} : U = V := by
      have hi : Subsingleton Z := Cardinal.le_one_iff_subsingleton.mp hsingle
      exact hi.elim _ _
    refine ⟨H,fun A => ?_⟩
    obtain ⟨J,hJ,hh⟩ := cover A
    have he : J = H := congrArg Subtype.val (hEq (U:=⟨J,hJ⟩) (V:=⟨H,hH⟩))
    exact he ▸ hh

#print axioms fixedColor_covers_iff
#print axioms prescribed_coefficients
end
end IU.Root.Ch17.JointGroups
