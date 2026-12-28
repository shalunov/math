import IU13BNativeMSCompleteSmall

namespace IU13B1.Large
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
variable {M : ZFCModel.{0}}

theorem internal_nested_assignment_union {G X Q E C : M.obj}
    (gm : M.Map G M.omega X)
    (stage : ∀ i, M.mem i M.omega → M.sub (M.app C i) Q ∧
      M.Map (M.app G i) (M.app C i) E)
    (nested : ∀ j, M.mem j M.omega → ∀ i, M.mem i j → M.sub (M.app G i) (M.app G j))
    (cover : ∀ a, M.mem a Q → ∃ i, M.mem i M.omega ∧ M.mem a (M.app C i)) :
    ∃ A, M.Map A Q E ∧ ∀ i, M.mem i M.omega → M.sub (M.app G i) A := by
  obtain ⟨P,p⟩ := M.cartesian Q E
  obtain ⟨A,hA⟩ := M.cut P (push G (M.env M.omega))
    (fun s => ∃ i g, M.mem i (s 2) ∧ M.atPair (s 1) i g ∧ M.mem (s 0) g)
    (by sets16410)
  change ∀ b, M.mem b A ↔ M.mem b P ∧ ∃ i g, M.mem i M.omega ∧
    M.atPair G i g ∧ M.mem b g at hA
  have domain : ∀ b, M.mem b A → ∃ a v, M.mem a Q ∧ M.mem v E ∧
      b = M.ordered a v := fun b bA => (p _).mp ((hA b).mp bA).1
  have split {a v} (av : M.atPair A a v) :
      ∃ i, M.mem i M.omega ∧ M.atPair (M.app G i) a v := by
    obtain ⟨_,i,g,iw,gg,ag⟩ := (hA _).mp av
    exact ⟨i,iw,(map_at gm gg).symm ▸ ag⟩
  have sub i (iw : M.mem i M.omega) : M.sub (M.app G i) A := by
    intro b bg
    obtain ⟨a,aC,eq⟩ := (stage _ iw).2.1 _ bg
    exact (hA _).mpr ⟨(p _).mpr ⟨a,_,(stage _ iw).1 _ aC,((stage _ iw).2.2 _ aC).1,eq⟩,
      _,_,iw,(gm.2 _ iw).2,bg⟩
  have r : M.Rel Q E A (M.atPair A) := ⟨domain,fun _ _ _ _ => Iff.rfl⟩
  obtain ⟨am,_⟩ := r.map (by
    intro a aQ
    obtain ⟨i,iw,ai⟩ := cover _ aQ
    have iv := (stage _ iw).2.2 _ ai
    refine ⟨_,iv.1,sub _ iw _ iv.2,fun v _ av => ?_⟩
    obtain ⟨j,jw,gv⟩ := split av
    rcases M.omega_ord.2.2 _ _ iw jw with rfl | ij | ji
    · exact (map_at (stage _ iw).2 gv).symm
    · exact (map_at (stage _ jw).2 gv).symm.trans (map_at (stage _ jw).2 (nested _ jw _ ij _ iv.2))
    · exact (map_at (stage _ iw).2 (nested _ iw _ ji _ gv)).symm)
  exact ⟨A,am,sub⟩

end IU13B1.Large
