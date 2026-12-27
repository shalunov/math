import IU13B1PowersUp

/-! Apply the preservation lemmas to the actual carrier. The smallness
needed of the name alphabet is exposed independently of the iteration
laws. No chain condition is used to infer a size bound. -/
namespace IU13B1.Large
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU11121.Forcing IU11121.Extension
variable {M : ZFCModel.{0}} {P : IU11121.Forcing.Order M.toSets}
  (A : Presentation P) {G : Set M.obj} (g : Generic P G) {k : M.obj}

theorem alphabet_bound {δ T D B L : M.obj} (h : Inaccessible M δ)
    (it : Iteration M L A.edges T D)
    (sm : Small M δ B)
    (codes : ∀ r x v, M.atPair T r (M.ordered x v) → M.mem v B) :
    Small M δ L := by
  obtain ⟨I,t⟩ := M.cartesian M.omegaTwo B
  apply h.iteration sm t
  intro p hp
  apply (M.laws.power_spec _ _).mpr
  obtain ⟨⟨l,_,W,sub,_,w⟩,q⟩ := (it.conditions _).mp hp
  intro z hz
  obtain ⟨x,v,rfl⟩ := l _ hz
  obtain ⟨r,_,_,rfl,u⟩ := q _ _ hz
  exact (t _).mpr ⟨_,_,sub _ (w _ ⟨v,hz⟩),codes r x v u,rfl⟩

theorem both_small {δ : M.obj} (h : Inaccessible M δ)
    (lt : M.mem δ k) (hk : Measurable M k) (s : Small M δ A.carrier) :
    Inaccessible (extension A g) (check A g δ) ∧
    (extension A g).mem (check A g δ) (check A g k) ∧
    Measurable (extension A g) (check A g k) := by
  obtain ⟨i,l,v⟩ := s
  exact ⟨inaccessible_upward A g h ⟨i,l,v⟩,(old_iff A g _ _).mpr lt,
    measurable_upward A g hk ⟨i,hk.1.1.1 _ lt _ l,v⟩⟩

theorem collapse_cardinals {δ I : M.obj} (h : Woodin M δ)
    (lt : M.mem δ k) (hk : Measurable M k)
    (prod : M.Product M.omegaOne (M.power M.omega) I)
    (graphs : M.sub A.carrier (M.power I)) :
    Inaccessible (extension A g) (check A g δ) ∧
    (extension A g).mem (check A g δ) (check A g k) ∧
    Measurable (extension A g) (check A g k) :=
  both_small A g h.1 lt hk (h.1.collapse prod graphs)

theorem iteration_cardinals {δ T D B : M.obj}
    (h : Inaccessible M δ) (lt : M.mem δ k) (hk : Measurable M k)
    (it : Iteration M A.carrier A.edges T D)
    (sm : Small M δ B)
    (codes : ∀ r x v, M.atPair T r (M.ordered x v) → M.mem v B) :
    Inaccessible (extension A g) (check A g δ) ∧
    (extension A g).mem (check A g δ) (check A g k) ∧
    Measurable (extension A g) (check A g k) :=
  both_small A g h lt hk (alphabet_bound A h it sm codes)

end IU13B1.Large
