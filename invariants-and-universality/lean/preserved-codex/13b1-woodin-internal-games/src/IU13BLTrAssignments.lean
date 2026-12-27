import IU13BLTables

/-! An arbitrary finite list of parameters for the paired formula
algebra. These assignments are only for the transfer test. They impose
no external standardness condition on the arity of the name tables. -/
namespace IU13B1.Large.Lift
open IU16410 IU16410.ZFCModel Emb
variable {M : ZFCModel.{0}} {X N j n : M.obj}

theorem coord (M : ZFCModel.{0}) (r : Nat) {i : M.obj} (h : M.mem i (num M r)) :
    ∃ k : Nat, k < r ∧ num M k = i := by
  induction r with
  | zero => exact (M.laws.empty_spec _ h).elim
  | succ r ih =>
    rcases (M.mem_succ _ _).mp h with p|p
    · obtain ⟨k,l,e⟩ := ih p
      exact ⟨k,by omega,e⟩
    · exact ⟨r,by omega,p.symm⟩

theorem fill (n : M.obj) {v : Nat → M.obj} (mv : ∀ i, M.mem (v i) X) (r : Nat) :
    ∃ s, M.Map s n X ∧ ∀ i, i < r → M.mem (num M i) n → M.app s (num M i) = v i := by
  induction r with
  | zero =>
    obtain ⟨s,m,_⟩ := constant n (mv 0)
    exact ⟨s,m,fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ r ih =>
    obtain ⟨s,m,f⟩ := ih
    obtain ⟨t,k,g,l⟩ := change_at (a := num M r) m (mv r)
    refine ⟨t,k,fun i hi h => ?_⟩
    by_cases e : i = r
    · subst i
      exact l h
    · exact (g _ h (num_ne M e)).symm.trans (f i (by omega) h)

theorem fits (r : Nat) {v : Nat → M.obj} (mv : ∀ i, M.mem (v i) X) :
    ∃ s, M.Map s (num M r) X ∧ Fits M (num M r) s v := by
  obtain ⟨s,m,g⟩ := fill (num M r) mv r
  refine ⟨s,m,fun i h => ?_⟩
  obtain ⟨k,l,t⟩ := coord M r h
  have e : k = i := Classical.byContradiction fun no => num_ne M no t
  exact g i (e ▸ l) h

theorem transfer (e : Elementary M X N j) {P : Pred M} (h : Adm M P)
    {v : Nat → M.obj} (mv : ∀ i, M.mem (v i) X) :
    P X v ↔ P N (fun i => M.app j (v i)) := by
  obtain ⟨r,k⟩ := h
  obtain ⟨U,u⟩ := M.map_space (num M r) X
  obtain ⟨V,w⟩ := M.map_space (num M r) N
  obtain ⟨D,F,d,f,g⟩ := k r (Nat.le_refl _) X N U V u w
  obtain ⟨s,m,l⟩ := fits r mv
  obtain ⟨t,a,b⟩ := fits r (fun i => (e.1.2 _ (mv i)).1)
  have h₁ := (u _).mpr m
  have h₂ := (w _).mpr a
  rw [← d.2 s h₁ _ l,← f.2 t h₂ _ b]
  apply e.2.2 _ (num_mem M r) U V u w D F g s t h₁ h₂
  intro i hi
  obtain ⟨z,_,rfl⟩ := coord M r hi
  rw [l _ hi,b _ hi]

end IU13B1.Large.Lift
