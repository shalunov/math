import IU632Chan

/-! Choice-on-Quotients, line 396. Restrict an injection to the ordinal tags.
The resulting range on the quotient side, including its union of real
representatives, has an internal injection into the model's omega. -/
open IU16410 IU823FO
namespace InvariantsUniversality.Chapter6.InternalJ
universe u
variable {M : Model.{u}}

theorem chan_tag_range (ad : AD M) {κ g : M.obj} (hk : M.Ordinal κ)
    (h : InjectsTags M κ g) :
    ∃ A, (∀ q, M.mem q A ↔ M.mem q (quot M) ∧
      ∃ α, M.mem α κ ∧ read M g (rightTag M α) = leftTag M q) ∧
      Embeds M (M.sUnion A) M.omega ∧ Embeds M A M.omega := by
  obtain ⟨A,hA⟩ := sep (M:=M) (quot M) (p:=fun q => ∃ α, Corresponds M κ g q α)
    (by unfold Corresponds leftTag rightTag; fo)
  refine ⟨A,hA,chan_countable ad hk (fun q x => ((hA q).mp x).1) ?_⟩
  have spec (q) (hq : M.mem q A) : Corresponds M κ g q (inverseTag M κ g q) := by
    obtain ⟨α,k⟩ := ((hA q).mp hq).2
    rwa [inverseTag_spec h k]
  obtain ⟨f,hf,happ⟩ := graph_exists_on A (B:=fun α => M.mem α κ)
    (v_inverseTag κ g (V.root M)) (fun q x => (spec q x).1)
  refine ⟨f,hf,?_⟩
  intro q r x y e
  rw [read_spec hf (happ q x),read_spec hf (happ r y)] at e
  have eq := (spec q x).2
  rw [e] at eq
  exact (op_inj (M:=M) (eq.symm.trans (spec r y).2)).2

end InvariantsUniversality.Chapter6.InternalJ
