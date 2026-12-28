import IU1712Relations
/-! The two finite-subset tests agree, including their internal bijections. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 2700000
noncomputable section
universe u
namespace IU1712.Join
open IUActualGroundForcing MixedBV.Ground MixedBV.Ground.Relative ZFSet
open IU1712.Code
variable {N L X Y Z D H K I E F T x y z a b : ZFSet.{u}} {m : Arrow}

variable (B : FiniteFrame N)

theorem stepEq : Step a b ↔ b = insert a a := by
  constructor
  · intro h
    exact ZFSet.ext fun z => Iff.trans (b := z = a ∨ z ∈ a) ⟨fun k => (h.2.2 z k).symm,
      fun k => k.elim (fun e => e.symm ▸ h.1) (h.2.1 z)⟩ mem_insert_iff.symm
  · rintro rfl
    exact ⟨mem_insert _ _,fun _ => mem_insert_of_mem _,fun _ k => (mem_insert_iff.mp k).symm⟩

theorem indexOf {n : ℕ} (h : x ∈ von n) : ∃ i : Fin n, x = von i.val := by
  induction n with
  | zero => exact (notMem_empty _ h).elim
  | succ n ih =>
    rw [von_succ] at h
    rcases mem_insert_iff.mp h with e|k
    · exact ⟨⟨n,Nat.lt_succ_self _⟩,e⟩
    · obtain ⟨i,rfl⟩ := ih k
      exact ⟨i.castSucc,rfl⟩

theorem vonOrd (n : ℕ) : OrdinalSet (von.{u} n) := by
  refine ⟨fun _ hi _ hj => von_subset hi hj,?_,?_⟩
  · intro i hi j hj _ hd
    obtain ⟨t,rfl⟩ := indexOf hi
    exact von_subset hj hd
  · intro i hi j hj
    obtain ⟨s,rfl⟩ := indexOf hi
    obtain ⟨t,rfl⟩ := indexOf hj
    rcases lt_trichotomy s.val t.val with e|e|e
    · exact .inl (von_lt e)
    · exact .inr (.inl (congrArg von e))
    · exact .inr (.inr (von_lt e))

theorem vonFin (n : ℕ) : FiniteOrdinal (von.{u} n) := by
  have d (i : ℕ) : Relative.Discrete (von.{u} i) := by
    cases i with
    | zero => rintro ⟨_,h,_⟩; exact (notMem_empty _ h).elim
    | succ i => exact fun _ => ⟨_,mem_insert (von i) (von i),stepEq.mpr rfl⟩
  refine ⟨vonOrd n,d n,?_⟩
  intro i hi
  obtain ⟨j,rfl⟩ := indexOf hi
  exact d j.val

theorem asNat (h : FiniteOrdinal x) : ∃ n, x = von n := by
  induction x using ZFSet.inductionOn with
  | _ x ih =>
    by_cases k : Nonvoid x
    · obtain ⟨i,hi,s⟩ := h.2.1 k
      obtain ⟨n,rfl⟩ := ih i hi ⟨h.1.sub hi,h.2.2 _ hi,
        fun _ hj => h.2.2 _ (h.1.1 _ hi _ hj)⟩
      exact ⟨n+1,stepEq.mp s⟩
    · exact ⟨0,ZFSet.ext fun i => ⟨fun hi => (k ⟨i,hi,rfl⟩).elim,
        fun hi => (notMem_empty _ hi).elim⟩⟩

include B in
theorem sizeFinite (hx : X ∈ N) {n : ℕ} (small : Into N X (von n)) :
    ∃ k, EqualSize N X (von k) := by
  obtain ⟨R,_,p,t⟩ := small
  choose f v q using fun i : ↥X => t _ i.property
  have : Finite ↥(von.{u} n) := (von_finite n).to_subtype
  have : Finite ↥X := Finite.of_injective (fun i : ↥X => (⟨f i,v i⟩ : ↥(von n))) (by
    intro i j eq
    exact Subtype.ext ((p _ (B.down hx i.property) _ (B.down (B.nat _) (v i))
      _ (B.down hx j.property) _ (B.down (B.nat _) (v j)) (q i) (q j)).mpr
        (congrArg Subtype.val eq)))
  let := Fintype.ofFinite ↥X
  let k := Fintype.card ↥X
  let e : ↥X ≃ Fin k := Fintype.equivFin _
  let r (i : ULift.{u} (Fin k)) := pair (e.symm i.down).val (von i.down.val)
  have rel {s t : ZFSet.{u}} : pair s t ∈ ZFSet.range r ↔
      ∃ i : Fin k, s = (e.symm i).val ∧ t = von i.val := by
    constructor
    · intro h
      obtain ⟨i,hi⟩ := ZFSet.mem_range.mp h
      exact ⟨i.down,pair_inj.mp hi.symm⟩
    · rintro ⟨i,rfl,rfl⟩
      exact ZFSet.mem_range_self (f := r) ⟨i⟩
  refine ⟨k,_,finite_range_mem B r (fun i => B.pairs
    (B.down hx (e.symm i.down).property) (B.nat _)),⟨⟨?_,?_⟩,?_⟩,?_⟩
  · intro z hz
    obtain ⟨i,rfl⟩ := ZFSet.mem_range.mp hz
    exact pair_mem_prod.mpr ⟨(e.symm i.down).property,von_lt i.down.isLt⟩
  · intro s hs
    let i := e ⟨s,hs⟩
    have hi : s = (e.symm i).val := congrArg Subtype.val (e.symm_apply_apply ⟨s,hs⟩).symm
    refine ⟨_,rel.mpr ⟨i,hi,rfl⟩,?_⟩
    intro t ht
    obtain ⟨j,hj,rfl⟩ := rel.mp ht
    rw [e.symm.injective (Subtype.ext (hj.symm.trans hi))]
  · intro s t w sw tw
    obtain ⟨i,rfl,rfl⟩ := rel.mp sw
    obtain ⟨j,rfl,h⟩ := rel.mp tw
    rw [show i = j from Fin.ext (von_inj h)]
  · intro t ht
    obtain ⟨i,rfl⟩ := indexOf ht
    exact ⟨_,(e.symm i).property,rel.mpr ⟨i,rfl,rfl⟩⟩

include B in
theorem leafTest : Leaves N omega X D ↔ Acyclic N X D := by
  constructor
  · rintro h T ht sub ne ⟨n,_,fin,F,hf,f,_⟩
    obtain ⟨k,rfl⟩ := asNat fin
    exact h T ht sub ⟨_,von_mem k,toInto ⟨F,hf,f⟩⟩ ne
  · rintro h T ht sub ⟨n,hn,small⟩ ne
    obtain ⟨k,rfl⟩ := omega_cases hn
    obtain ⟨i,eq⟩ := sizeFinite B ht small
    exact h T ht sub ne ⟨_,B.nat i,vonFin i,eq⟩

end IU1712.Join
end
