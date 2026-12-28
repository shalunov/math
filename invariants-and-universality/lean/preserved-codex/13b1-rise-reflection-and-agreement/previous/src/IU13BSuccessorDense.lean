import IU13BWorldFailure
import DyaLabels

namespace IU13B.ModelBT.Wadge.Rank.Successor
open IU16410 IU16410.ZFCModel IU11121.Forcing Line.Lz Line.Dyad
open IU13B2.Dyadic IU13B1.Large
variable {M E : ZFCModel.{0}} {P V T X p q x y i j A B α β : M.obj} {G : Set M.obj}
set_option maxHeartbeats 1600000

theorem vacant (a : Prescriptions M P) (h : Valid M p) (b : M.mem β M.omegaOne) :
    ∃ i x y, M.mem i M.omegaOne ∧ ¬M.mem i β ∧ Entry M P i x y ∧ ¬Has M p x := by
  obtain ⟨D,sm,d⟩ := h.2.2.1
  obtain ⟨U,u⟩ := M.cut M.omegaOne (push D (M.env P))
    (fun s => ∃ x y, M.mem x (s 1) ∧ Entry M (s 2) (s 0) x y)
    (by apply ZFCModel.D.some; apply ZFCModel.D.some; apply ZFCModel.D.both
        · apply ZFCModel.D.atom
        · apply entry_code)
  change ∀ i, M.mem i U ↔ M.mem i M.omegaOne ∧ ∃ x y, M.mem x D ∧ Entry M P i x y at u
  obtain ⟨R,v⟩ := M.relate U D (M.env P)
    (fun s => ∃ y, Entry M (s 2) (s 0) (s 1) y) (by apply ZFCModel.D.some; apply entry_code)
  change M.Rel U D R (fun i x => ∃ y, Entry M P i x y) at v
  have small : M.AtMost U M.omega := by
    refine ZFCModel.trans (disjoint_codes v ?_ ?_) sm
    · intro i hi
      obtain ⟨_,x,y,s,t⟩ := (u _).mp hi
      exact ⟨x,s,y,t⟩
    rintro i j x _ _ _ ⟨y,l⟩ ⟨z,r⟩
    exact a.distinct i j x y z l r
  obtain ⟨Z,k,m⟩ := join_small small (below_one b)
  have free : ∃ i, M.mem i M.omegaOne ∧ ¬M.mem i Z := by
    apply Classical.byContradiction
    intro n
    exact uncountable M (ZFCModel.trans (sub_bound fun i hi =>
      Classical.byContradiction fun f => n ⟨i,hi,f⟩) k)
  obtain ⟨i,hi,ni⟩ := free
  obtain ⟨Y,t,g⟩ := a.map
  obtain ⟨x,y,_,_,e⟩ := (t _).mp (g.2 _ hi).1
  have l : Entry M P i x y := by unfold Entry; rw [←e]; exact (g.2 _ hi).2
  exact ⟨i,x,y,hi,fun v => ni ((m _).mpr (.inr v)),l,
    fun w => ni ((m _).mpr (.inl ((u _).mpr ⟨hi,x,y,(d _).mpr w,l⟩)))⟩

theorem prescribe (a : Prescriptions M P) (h : Valid M p) (b : M.mem β M.omegaOne) :
    ∃ q, Refines (IU13B2.Dyadic.first M) q p ∧ ∃ i x y, M.mem i M.omegaOne ∧
      ¬M.mem i β ∧ Entry M P i x y ∧ M.atPair q x y := by
  obtain ⟨i,x,y,hi,k,e,n⟩ := vacant a h b
  obtain ⟨Y,t,g⟩ := a.map
  have c := (g.2 _ hi).1
  rw [map_at g e] at c
  obtain ⟨z,w,hz,hw,l⟩ := (t _).mp c
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) l
  obtain ⟨q,r,u⟩ := single h hz hw n
  exact ⟨q,r,i,x,y,hi,k,e,u⟩

end IU13B.ModelBT.Wadge.Rank.Successor
