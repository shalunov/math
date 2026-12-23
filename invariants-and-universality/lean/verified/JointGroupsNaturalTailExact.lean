module
public import JointGroupsBinaryGraphExact
public import WrhoUpper
public import SmallCoverTailMinimum

@[expose] public section
open scoped Cardinal
universe u
namespace IU.Root.Ch17.JointGroups
open IU.Root IU.ValencyUpper
noncomputable section

abbrev Komega := ℵ_ (Ordinal.omega0 : Ordinal.{u})
abbrev tailScale (m : ℕ) (i : ULift.{u} ℕ) : Cardinal.{u} := finiteSuccessorTail ℵ₀ m i

theorem tailScale_eq_aleph (m : ℕ) (i : ULift.{u} ℕ) :
    tailScale m i = ℵ_ ((m+i.down : ℕ) : Ordinal.{u}) := by
  change Order.succ^[m+i.down] (ℵ₀ : Cardinal.{u}) = _
  generalize m+i.down = n
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply',ih,Cardinal.succ_aleph,Nat.cast_succ]

theorem tailScale_infinite (m : ℕ) (i : ULift.{u} ℕ) : ℵ₀ ≤ tailScale m i := by
  rw [tailScale_eq_aleph]
  exact Cardinal.aleph0_le_aleph _

theorem tailScale_lt (m : ℕ) (i : ULift.{u} ℕ) : tailScale m i < Komega.{u} :=
  (tailScale_eq_aleph m i).trans_lt (Cardinal.aleph_lt_aleph.mpr (Ordinal.natCast_lt_omega0 _))

theorem tailScale_power (m : ℕ) (i : ULift.{u} ℕ) :
    tailScale m i ^ ℵ₀ = max (tailScale m i) (2 ^ ℵ₀) :=
  finite_successor_power_eq_max ℵ₀ le_rfl (m+i.down)

def emptyExceptions {I : Type u} [Nonempty I] : ExceptionIdeal I where
  sets := {s | s = ∅}
  empty_mem := rfl
  downward := fun h ht => Set.eq_empty_iff_forall_notMem.mpr
    (fun i hi => Set.notMem_empty i (ht ▸ h hi))
  union_mem := fun hs ht => by change _ ∪ _ = ∅; rw [hs,ht,Set.empty_union]
  proper := by
    intro h
    exact Set.univ_nonempty.ne_empty h

theorem emptyOutside_iff {I : Type u} [Nonempty I] (p : I → Prop) :
    CoversOutside (emptyExceptions (I:=I)) p ↔ ∀ i, p i := by
  change {i | ¬ p i} = ∅ ↔ _
  classical
  refine ⟨fun h i => by_contra fun hi => Set.notMem_empty i (h ▸ hi),?_⟩
  exact fun h => Set.eq_empty_iff_forall_notMem.mpr (fun i hi => hi (h i))

theorem emptyJoint_cover_iff {I : Type u} [Nonempty I] {A B : I → Type u}
    (R : ∀ i, A i → B i → Prop) (q : Cardinal.{u}) :
    JointCover emptyExceptions R q ↔ CofinalAt (fun (a : ∀ i, A i) (b : ∀ i, B i) => ∀ i, R i (a i) (b i)) q := by
  constructor
  · rintro ⟨F,hF,h⟩
    exact ⟨F,hF,fun A => by
      obtain ⟨B,hB,hAB⟩ := h A
      exact ⟨B,hB,(emptyOutside_iff (fun i => R i (A i) (B i))).mp hAB⟩⟩
  · rintro ⟨F,hF,h⟩
    exact ⟨F,hF,fun A => by
      obtain ⟨B,hB,hAB⟩ := h A
      exact ⟨B,hB,(emptyOutside_iff (fun i => R i (A i) (B i))).mpr hAB⟩⟩

def naturalSuccessorTail (m : ℕ) (hm : 1 ≤ m) :
    ULift.{u} ℕ ≃ SuccessorEntry Komega.{u} (ladderCard ℵ₀ m) := by
  classical
  let f (i : ULift.{u} ℕ) := DegreeCode.encode Komega (tailScale m i) (tailScale_lt m i)
  have hf (i : ULift.{u} ℕ) : (f i).value = tailScale m i := DegreeCode.value_encode _ _ _
  let F (i : ULift.{u} ℕ) : SuccessorEntry Komega.{u} (ladderCard ℵ₀ m) :=
    ⟨f i,hf i ▸ ⟨(ladderCard_strictMono (ℵ₀ : Cardinal.{u})).monotone (Nat.le_add_right m i.down),by
      have hs : 0 < m+i.down := hm.trans (Nat.le_add_right m i.down)
      obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
      refine ⟨ladderCard ℵ₀ n,?_⟩
      change Order.succ (Order.succ^[n] (ℵ₀ : Cardinal.{u})) = Order.succ^[m+i.down] ℵ₀
      rw [hn,Function.iterate_succ_apply']⟩⟩
  have hF (i : ULift.{u} ℕ) : entryScale (F i) = tailScale m i := hf i
  refine Equiv.ofBijective F ⟨?_,?_⟩
  · intro i j h
    have he := (hF i).symm.trans ((congrArg entryScale h).trans (hF j))
    change ladderCard ℵ₀ (m+i.down) = ladderCard ℵ₀ (m+j.down) at he
    exact ULift.ext (Nat.add_left_cancel ((ladderCard_strictMono (ℵ₀ : Cardinal.{u})).injective he))
  · intro i
    have hθ : ℵ₀ ≤ entryScale i := ((ladderCard_strictMono (ℵ₀ : Cardinal.{u})).monotone
      (Nat.zero_le m)).trans i.property.1
    obtain ⟨n,hn⟩ := ladderCard_surj_interval ℵ₀ Komega (entryScale i)
      wrho_ladder_at_omega hθ i.val.value_lt
    have hmn : m ≤ n := (ladderCard_strictMono (ℵ₀ : Cardinal.{u})).le_iff_le.mp (hn.symm ▸ i.property.1)
    refine ⟨ULift.up (n-m),entryScale_injective ?_⟩
    rw [hF]
    change ladderCard ℵ₀ (m+(n-m)) = _
    rwa [Nat.add_sub_of_le hmn]

theorem naturalSuccessorTail_scale (m : ℕ) (hm : 1 ≤ m) (i : ULift.{u} ℕ) :
    entryScale (naturalSuccessorTail m hm i) = tailScale m i := by
  change (DegreeCode.encode Komega (tailScale m i) (tailScale_lt m i)).value = _
  exact DegreeCode.value_encode _ _ _

/-- Reindex the ordinary graph product at exactly matching, actual cardinal bounds. -/
theorem graphProduct_reindex {I L : Type u} {b : I → Cardinal.{u}} {d : L → Cardinal.{u}}
    (e : I ≃ L) (h : ∀ i, d (e i) = b i) (q : Cardinal.{u}) :
    CofinalAt (fun (A B : Tuple b) => ∀ i, A i ≤ B i) q ↔
      CofinalAt (fun (A B : Tuple d) => ∀ i, A i ≤ B i) q := by
  have he : b = fun i => d (e i) := funext fun i => (h i).symm
  subst b
  let E := Equiv.piCongrLeft (fun j => GraphCode (d j)) e
  have hE (A B : Tuple (fun i => d (e i))) : (∀ i, A i ≤ B i) ↔ (∀ j, E A j ≤ E B j) := by
    constructor
    · intro h' j
      obtain ⟨i,rfl⟩ := e.surjective j
      simpa only [E,Equiv.piCongrLeft_apply_apply] using h' i
    · intro h' i
      simpa only [E,Equiv.piCongrLeft_apply_apply] using h' (e i)
  exact ⟨cofinalAt_of_coding E.symm E (fun A B h' => by
      have hh := (hE (E.symm A) B).mp h'
      rwa [E.apply_symm_apply] at hh) q,
    cofinalAt_of_coding E E.symm (fun A B h' => (hE A (E.symm B)).mpr (by
      rwa [E.apply_symm_apply])) q⟩

#print axioms naturalSuccessorTail_scale
#print axioms graphProduct_reindex
end
end IU.Root.Ch17.JointGroups
