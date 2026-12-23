module
public import WholeStarLadderExact

@[expose] public section
open scoped Cardinal Classical
universe u
namespace IU.Root.BlockIncidence.WholeStar.Body
noncomputable section

def rank (m : Cardinal.{u}) : ℕ → Cardinal.{u}
  | 0 => Order.succ m
  | n+1 => Order.succ (rank m n)

theorem rank_eq (m : Cardinal.{u}) (n : ℕ) : rank m n = Order.succ^[n+1] m := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Order.succ (rank m n) = _
    rw [ih]
    conv_rhs => rw [Function.iterate_succ_apply']

theorem rank_mono (m : Cardinal.{u}) : Monotone (rank m) :=
  monotone_nat_of_le_succ (fun _ => Order.le_succ _)

theorem mu_lt_rank (m : Cardinal.{u}) (n : ℕ) : m < rank m n :=
  (Order.lt_succ m).trans_le (rank_mono m (Nat.zero_le n))

theorem rank_lt_ladder (m : Cardinal.{u}) (n : ℕ) : rank m n < ladder m := by
  refine (Order.lt_succ (rank m n)).trans_le ?_
  change rank m (n+1) ≤ ladder m
  rw [rank_eq]
  exact le_ciSup (f:=fun i : ULift.{u} ℕ => Order.succ^[i.down] m) Cardinal.bddAbove_of_small
    (ULift.up ((n+1)+1))

theorem rank_complete {a m : Cardinal.{u}} (hm : m < a) (ha : a < ladder m) :
    ∃ n, a = rank m n := by
  have bounded : ∀ n, a ≤ rank m n → ∃ i, a = rank m i := by
    intro n
    induction n with
    | zero => exact fun h => ⟨0,h.antisymm (Order.succ_le_of_lt hm)⟩
    | succ n ih =>
      intro h
      by_cases hl : a ≤ rank m n
      · exact ih hl
      · exact ⟨n+1,h.antisymm (Order.succ_le_of_lt (lt_of_not_ge hl))⟩
  obtain ⟨i,hi⟩ := exists_lt_of_lt_ciSup' (show a < (⨆ i : ULift.{u} ℕ, Order.succ^[i.down] m) from ha)
  apply bounded i.down
  rw [rank_eq,Function.iterate_succ_apply']
  exact hi.le.trans (Order.le_succ _)

theorem ladder_tail_count (m : Cardinal.{u}) :
    Cardinal.mk (BridgePacket.Tail (ladder m) (Order.succ m)) ≤ ℵ₀ := by
  classical
  let I := BridgePacket.Tail (ladder m) (Order.succ m)
  have repr (d : I) : ∃ n, d.val.value = rank m n :=
    rank_complete ((Order.lt_succ m).trans_le d.property) d.val.value_lt
  let f (d : I) : ULift.{u} ℕ := ⟨(repr d).choose⟩
  have hf : Function.Injective f := by
    intro d e he
    apply Subtype.ext
    apply IU.ValencyUpper.DegreeCode.value_injective
    exact (repr d).choose_spec.trans ((congrArg (rank m) (congrArg ULift.down he)).trans
      (repr e).choose_spec.symm)
  exact (Cardinal.mk_le_of_injective hf).trans_eq (by simp)

theorem ladder_tail_sup (m : Cardinal.{u}) :
    (⨆ d : BridgePacket.Tail (ladder m) (Order.succ m), d.val.value) = ladder m := by
  apply le_antisymm
  · exact ciSup_le' fun d => d.val.value_lt.le
  · unfold ladder
    apply ciSup_le'
    intro i
    let r := rank m i.down
    let d := IU.ValencyUpper.DegreeCode.encode (ladder m) r (rank_lt_ladder m i.down)
    have he : d.value = r := IU.ValencyUpper.DegreeCode.value_encode (ladder m) r _
    let j : BridgePacket.Tail (ladder m) (Order.succ m) :=
      ⟨d,(rank_mono m (Nat.zero_le i.down)).trans_eq he.symm⟩
    have hStep : Order.succ^[i.down] m ≤ rank m i.down := by
      rw [rank_eq]
      conv_rhs => rw [Function.iterate_succ_apply']
      exact Order.le_succ _
    have hBdd : BddAbove (Set.range (fun d : BridgePacket.Tail (ladder m) (Order.succ m) => d.val.value)) :=
      ⟨ladder m,by rintro a ⟨d,hd⟩; exact (le_of_eq hd.symm).trans d.val.value_lt.le⟩
    exact hStep.trans (he.symm.le.trans (le_ciSup hBdd j))

#print axioms rank_complete
#print axioms ladder_tail_count
#print axioms ladder_tail_sup
end
end IU.Root.BlockIncidence.WholeStar.Body
