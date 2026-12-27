import IU11122SplitSum

set_option maxHeartbeats 16000000
set_option maxRecDepth 5200
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU11121.Forcing IU11121.Extension IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {i j k x y b c u v w a d e f g p q r t s n l h o z μ ν η : V.obj}
variable {S X Y Z U H Q T R P J W I : V.obj}
variable {A B C D E F G K L M N₀ : N V}
variable {A₀ A₁ B₀ B₁ C₀ C₁ D₀ D₁ I₀ J₀ H₀ K₀ : N V}

theorem split_prefixes (cat : OpenCatalog V J) (len : LengthGraph V J h)
    (mp : V.Map p V.omega J)
    (rule : ∀ i, V.mem i V.omega →
      (V.app q i = openPad V ∧ V.app p i = V.app r i) ∨
      (V.app r i = openPad V ∧ V.app p i = V.app q i))
    (a : Totals V h q x) (b : Totals V h r y) (t : Totals V h p z)
    (mk : V.mem k V.omega) : SplitSum V (V.app x k) (V.app y k) (V.app z k) := by
  obtain ⟨_,mx⟩ := a.1
  obtain ⟨_,my⟩ := b.1
  obtain ⟨_,mz⟩ := t.1
  let test := fun n => ∃ u v w, V.atPair x n u ∧ V.atPair y n v ∧ V.atPair z n w ∧ SplitSum V u v w
  have read (i) (mi : V.mem i V.omega) :
      test i ↔ SplitSum V (V.app x i) (V.app y i) (V.app z i) := by
    constructor
    · rintro ⟨u,v,w,e,f,g,s⟩
      rw [map_at mx e,map_at my f,map_at mz g]
      exact s
    exact fun h => ⟨_,_,_,(mx.2 _ mi).2,(my.2 _ mi).2,(mz.2 _ mi).2,h⟩
  have ind := V.induct (push x (push y (V.env z))) (fun t =>
    ∃ u v w, V.atPair (t 1) (t 0) u ∧ V.atPair (t 2) (t 0) v ∧
      V.atPair (t 3) (t 0) w ∧ SplitSum V u v w) (by
        repeat' first | apply dSplitSum | apply D.atPair | apply D.some | apply D.both)
  have alln : ∀ n, V.mem n V.omega → test n := by
    apply ind
    · apply (read _ V.laws.infinity.1.1).mpr
      rw [a.2.1,b.2.1,t.2.1]
      exact split_initial
    intro n mn ih
    have sn := V.laws.infinity.1.2 _ mn
    have ax := (a.2.2 _ mn).2
    have ay := (b.2.2 _ mn).2
    have az := (t.2.2 _ mn).2
    have s := (read n mn).mp ih
    obtain ⟨i,j,hj,wt⟩ := length_rational len (mp.2 _ mn).1
    apply (read _ sn).mpr
    rcases rule n mn with ⟨eq,e⟩|⟨eq,e⟩
    · rw [eq,pad_zero len cat] at ax
      rw [← add_no_charge ax]
      rw [← e] at ay
      exact split_rotate (split_more (split_rotate s) wt hj (b.2.2 _ sn).1 (t.2.2 _ sn).1 ay az)
    rw [eq,pad_zero len cat] at ay
    rw [← add_no_charge ay]
    rw [← e] at ax
    exact split_more s wt hj (a.2.2 _ sn).1 (t.2.2 _ sn).1 ax az
  exact (read _ mk).mp (alln _ mk)

theorem unfilled_prefix (cat : OpenCatalog V J) (len : LengthGraph V J h)
    (t : Totals V h p s) (mk : V.mem k V.omega)
    (no : ∀ i, V.mem i k → V.app p i = openPad V) : V.app s k = V.empty := by
  obtain ⟨_,ms⟩ := t.1
  let test := fun n => V.sub n k → V.atPair s n V.empty
  have ind := V.induct (push k (push s (V.env V.empty))) (fun z =>
    V.sub (z 0) (z 1) → V.atPair (z 2) (z 0) (z 3)) (by int16410)
  have alln : ∀ n, V.mem n V.omega → test n := by
    apply ind
    · intro _
      have e := (ms.2 _ V.laws.infinity.1.1).2
      rw [t.2.1] at e
      exact e
    intro n mn ih sub
    have m := sub _ ((V.mem_succ _ _).mpr (.inr rfl))
    have ad := (t.2.2 _ mn).2
    rw [no _ m,pad_zero len cat] at ad
    have eq : V.app s n = V.empty := map_at ms (ih (fun i mi => sub i ((V.mem_succ _ _).mpr (.inl mi))))
    have next := (ms.2 _ (V.laws.infinity.1.2 _ mn)).2
    rw [← add_no_charge ad,eq] at next
    exact next
  exact map_at ms (alln _ mk (fun _ h => h))

end
end IU11122
