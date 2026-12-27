import I8111Inverse

/-! Internal countable unions, the exact sigma family on the path chart, and determination of all its Borel payoffs. -/
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8111DC.TreeGame.Challenge
universe u
variable {M : Model.{u}}
open Classical Tower
set_option maxHeartbeats 4200000
set_option maxRecDepth 5100
variable {Γ : Type u} {C : Ctx M Γ}
variable {u v d e j o α β : Γ → M.obj} {i l' : Γ → N M}
variable {T T₀ T₁ : Tree M} {r : Prop} {K : M.obj} {A B F G H L J P Q R U W X Y a b f g h p q s t w x y z : M.obj}
variable {k n m l : N M} {c : ClosedPayoff T P}

variable {E Z : M.obj}


theorem union_good (ac : Brief824.Relative.choice M.toSets)
    (a : ∀ i : N M, Good T (read M E i.v))
    (e : ∀ p, Path T p → (M.mem p P ↔ ∃ i : N M, M.mem p (read M E i.v))) :
    Good T P := by
  intro D G j n
  obtain ⟨A,sys,rfl,rfl⟩ := exists_system ac a n j
  refine ⟨_,inverse sys ac,inverse_fixing sys ac,?_⟩
  intro p v t
  obtain ⟨i,f⟩ := (e _ (j.path ((coordinate sys ac 0).path v))).mp t
  obtain ⟨m,w⟩ := opens_at sys ac i _ v f
  exact ⟨m,fun q b h => (e _ (j.path ((coordinate sys ac 0).path b))).mpr ⟨i,w q b h⟩⟩

theorem bank_sigma (ac : Brief824.Relative.choice M.toSets) (T : Tree M) :
    (chart T).Sigma (bank T) := by
  have g (P) (h : (chart T).Has (bank T) P) : Good T P := ((mem_bank _ _).mp h.2).2
  constructor
  · intro P h o
    exact (mem_bank T P).mpr ⟨h,open_good ((open_iff T P).mp o)⟩
  · intro P h Q u e
    exact (mem_bank T Q).mpr ⟨u,(g _ h).neg ac (fun p v => e ⟨p,v⟩)⟩
  · intro P Q h t H u e
    exact (mem_bank T H).mpr ⟨u,(g _ h).inter (g _ t) (fun p v => e ⟨p,v⟩)⟩
  intro G h P u e
  exact (mem_bank T P).mpr ⟨u,union_good ac (E:=G) (fun i => g _ (h i)) (fun p v => e ⟨p,v⟩)⟩

theorem borel_good (ac : Brief824.Relative.choice M.toSets)
    (a : (chart T).Borel ((chart T).test P)) : Good T P := by
  obtain ⟨G,h,e⟩ := a _ (bank_sigma ac T)
  exact ((mem_bank _ _).mp h.2).2.congr (fun p v => e ⟨p,v⟩)

theorem borel_determined (ac : Brief824.Relative.choice M.toSets)
    (a : (chart T).Borel ((chart T).test P)) : Determined T P :=
  (borel_good ac a).determined ac

end IU8111DC.TreeGame.Challenge
