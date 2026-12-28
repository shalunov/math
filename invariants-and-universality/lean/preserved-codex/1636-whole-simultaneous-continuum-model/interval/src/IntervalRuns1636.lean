import IntervalOmission1636
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
noncomputable section
namespace IU1636.Relative
open IU16410 (ZFCModel ordered_inj)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing
open IU16410.Construct (join join_iff join_bound collect collect_df collect_iff)
open IU1634 IU1634.Native IU1634.Native.Lock IU1634.Native.Canvas
open IU1634.Native.Canvas.System
open IU1634.Native.Face (totalize)
variable {V : ZFCModel.{0}} {P Q : Poset V} {G : Set V.obj}
  {X Y Z A B C D S T R k K o p q r a b f l i j x y t : V.obj}
namespace Interval
open IU1634.Native.Palette (pair_of)
open Face (Within)
variable {U W F L M H I J E N u w z n m d e : V.obj}

/-- At coordinate (k,r) use the entire zero run containing r. Two zeroes
are in the same run iff there is no intervening one. -/
def Run (V : ZFCModel.{0}) (F k r i : V.obj) :=
  V.mem i k ∧ V.mem r k ∧ ¬ V.atPair F i k ∧ ¬ V.atPair F r k ∧
    ∀ p, V.mem p k → V.atPair F p k → (V.mem p i ↔ V.mem p r)

def Left (V : ZFCModel.{0}) (F k r b : V.obj) :=
  ∃ i, Run V F k r i ∧ V.mem i b ∧ ¬ V.atPair F i b

def Right (V : ZFCModel.{0}) (F k r b : V.obj) :=
  ∃ j, Run V F k r j ∧ V.mem b j ∧ V.atPair F b j

def Last (V : ZFCModel.{0}) (F k b : V.obj) := V.mem b k ∧ V.atPair F b k

theorem incompatible (hk : V.mem k V.omegaTwo)
    (a : Left V F k r b) (c : Right V F k r b) (w : Last V F k b) : False := by
  obtain ⟨i,h,ib,_⟩ := a
  obtain ⟨j,g,bj,_⟩ := c
  have lt := (h.2.2.2.2 _ w.1 w.2).mpr ((g.2.2.2.2 _ w.1 w.2).mp bj)
  exact IU16410.not_self V _ ((inf_two V).1.1.2.1 _ ((inf_two V).1.1.1 _ hk _ w.1) _ ib _ lt)

theorem run_self (ik : V.mem i k) (z : ¬ V.atPair F i k) : Run V F k i i :=
  ⟨ik,ik,z,z,fun _ _ _ => Iff.rfl⟩

theorem ends (hk : V.mem k V.omegaTwo) (jk : V.mem j k) (ij : V.mem i j)
    (u : Uniform V F i j k) :
    Run V F k i i ∧ ∀ r, (Run V F k r i ↔ Run V F k r j) := by
  have h := (inf_two V).1.1
  have ik := h.2.1 _ hk _ jk _ ij
  have l : Within V j i := (V.mem_succ _ _).mpr (.inl ij)
  have a := u _ l ((V.mem_succ _ _).mpr (.inr rfl))
  have b := u _ ((V.mem_succ _ _).mpr (.inr rfl)) l
  have m (p) (hp : V.mem p k) (v : V.atPair F p k) : V.mem p i ↔ V.mem p j := by
    refine ⟨fun t => h.2.1 _ (h.1 _ hk _ jk) _ ij _ t,fun t => ?_⟩
    rcases (ord_mem h hk).2.2 _ _ ik hp with e|e|e
    · exact (u _ ((V.mem_succ _ _).mpr (.inl t)) ((V.mem_succ _ _).mpr (.inr e)) v).elim
    · exact (u _ ((V.mem_succ _ _).mpr (.inl t)) ((V.mem_succ _ _).mpr (.inl e)) v).elim
    exact e
  refine ⟨run_self ik a,fun r => ⟨?_,?_⟩⟩
  · rintro ⟨_,d,_,w,t⟩
    exact ⟨jk,d,b,w,fun p hp v => (m p hp v).symm.trans (t _ hp v)⟩
  rintro ⟨_,d,_,w,t⟩
  exact ⟨ik,d,a,w,fun p hp v => (m p hp v).trans (t _ hp v)⟩

end Interval
end IU1636.Relative
