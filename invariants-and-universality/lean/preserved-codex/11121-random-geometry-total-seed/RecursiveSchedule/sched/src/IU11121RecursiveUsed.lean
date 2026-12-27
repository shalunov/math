import IU11121RecursiveTasks
set_option maxHeartbeats 16000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.Recursive
open IU11121.ProductSpace
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F I J K L X Y Z Q μ ν ρ : V.obj}
variable {M : V.obj}
variable (slot : Slot V i k K J M) (sc : Schedule V F f g Y D M r)

theorem Slot.test (s : Slot V i k K J M) :
    Entry V M n x a j ↔ V.mem n k ∧ V.mem x i ∧ V.mem a k ∧ V.mem j k := by
  have h : Entry V M n x a j ↔ V.atPair M n (V.ordered x (V.ordered a j)) := ⟨Entry.edge,entry⟩
  rw [h]
  unfold Sets.atPair
  rw [prod_mem s.2.2,prod_mem s.2.1,prod_mem s.1]

theorem Schedule.unique (plan : Schedule V F f g Y D M r)
    (e : Entry V r n x a j) (h : Entry V r n y b l) : x = y ∧ a = b ∧ j = l := by
  obtain ⟨u,v⟩ := ordered_inj (M := V) (plan.2.1 _ _ _ e.edge h.edge)
  exact ⟨u,ordered_inj (M := V) v⟩

include slot sc

theorem in_slot (e : Entry V r n x a j) :
    V.mem n k ∧ V.mem x i ∧ V.mem a k ∧ V.mem j k :=
  slot.test.mp (entry (sc.1 _ e.edge))

theorem consistent (ord : V.Ordinal k) (e : Entry V r n x a j) (h : Entry V r m y b l) :
    Compatible V x a j y b l := by
  rcases ord.2.2 _ _ (in_slot slot sc e).1 (in_slot slot sc h).1 with rfl|u|u
  · obtain ⟨rfl,rfl,rfl⟩ := sc.unique e h
    exact ⟨fun _ => ⟨rfl,rfl⟩,fun _ => rfl⟩
  · have rev := (sc.2.2.1 _ _ _ _ h).2.2 _ _ _ _ u e
    exact ⟨fun eq => ⟨(rev.1 eq.symm).1.symm,(rev.1 eq.symm).2.symm⟩,
      fun eq => (rev.2 eq.symm).symm⟩
  exact (sc.2.2.1 _ _ _ _ e).2.2 _ _ _ _ u h

theorem earlier (nw : V.AtMost n w) :
    ∃ H U, V.AtMost H w ∧ V.AtMost U w ∧ V.sub U k ∧
      (∀ x, V.mem x H ↔ ∃ m a j, V.mem m n ∧ Entry V r m x a j) ∧
      ∀ m x a j, V.mem m n → Entry V r m x a j → V.mem a U := by
  obtain ⟨H,hH⟩ := V.cut i (push r (V.env n))
    (fun z => ∃ m a j, V.mem m (z 2) ∧ Entry V (z 1) m (z 0) a j)
    (by unfold Entry; sets16410)
  obtain ⟨U,hU⟩ := V.cut k (push r (V.env n))
    (fun z => ∃ m x j, V.mem m (z 2) ∧ Entry V (z 1) m x (z 0) j)
    (by unfold Entry; sets16410)
  have test (x) : V.mem x H ↔ ∃ m a j, V.mem m n ∧ Entry V r m x a j := by
    refine (hH _).trans ⟨And.right,fun h => ⟨?_,h⟩⟩
    obtain ⟨_,_,_,_,e⟩ := h
    exact (in_slot slot sc e).2.1
  obtain ⟨S,hS⟩ := V.relate H n (V.env r)
    (fun z => ∃ a j, Entry V (z 2) (z 1) (z 0) a j) (by unfold Entry; sets16410)
  obtain ⟨T,hT⟩ := V.relate U n (V.env r)
    (fun z => ∃ x j, Entry V (z 2) (z 1) x (z 0) j) (by unfold Entry; sets16410)
  refine ⟨H,U,ZFCModel.trans (disjoint_codes hS ?_ ?_) nw,
    ZFCModel.trans (disjoint_codes hT ?_ ?_) nw,fun _ m => ((hU _).mp m).1,test,
    fun m x a j hm e => (hU _).mpr ⟨(in_slot slot sc e).2.2.1,m,x,j,hm,e⟩⟩
  · intro x hx
    obtain ⟨m,a,j,hm,e⟩ := (test _).mp hx
    exact ⟨m,hm,a,j,e⟩
  · rintro _ _ _ _ _ _ ⟨_,_,e⟩ ⟨_,_,h⟩
    exact (sc.unique e h).1
  · intro a ha
    obtain ⟨_,m,x,j,hm,e⟩ := (hU _).mp ha
    exact ⟨m,hm,x,j,e⟩
  rintro _ _ _ _ _ _ ⟨_,_,e⟩ ⟨_,_,h⟩
  exact (sc.unique e h).2.1

end
end IU11121.Spectra.Recursive
