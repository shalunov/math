import IU11121Support
/-! Fresh columns in the ground product at the actual second uncountable
cardinal. Families and previous column choices may have size aleph one. -/
set_option maxHeartbeats 5000000
open IU16410 IU16410.ZFCModel
namespace IU11121.Extension
variable {V : ZFCModel.{0}} {j x k i f a b r u y ν : V.obj}
theorem free_column {s : V.obj} (sk : V.AtMost s V.omegaOne)
    (uκ : V.sub u V.omegaTwo) (uk : V.AtMost u V.omegaOne) :
    ∃ α, V.mem α V.omegaTwo ∧ ¬ V.mem α u ∧ ∀ n, ¬ V.mem (V.ordered α n) s := by
  obtain ⟨T,ht⟩ := V.cut V.omegaTwo (V.env s)
    (fun e => ∃ n, V.atPair (e 1) (e 0) n) (by int16410)
  have h (z) : V.mem z T ↔ V.mem z V.omegaTwo ∧ ∃ n, V.atPair s z n := ht z
  obtain ⟨R,r'⟩ := V.relate T s (V.env s)
    (fun e => ∃ n, e 1 = V.ordered (e 0) n) (by int16410)
  have small : V.AtMost T s := by
    apply disjoint_codes r'
    · intro z hz
      obtain ⟨_,n,p⟩ := (h _).mp hz
      exact ⟨V.ordered z n,p,n,rfl⟩
    · rintro a b y _ _ _ ⟨n,e⟩ ⟨m,q⟩
      exact (ordered_inj (M := V) (e.symm.trans q)).1
  have inf : V.InfiniteCard V.omegaOne := ⟨V.laws.omegaOne_spec.1,.inr V.laws.omegaOne_spec.2.1⟩
  obtain ⟨B,_,bk,tb,ub⟩ := double_bound (V := V) inf
    (a := T) (fun z hz => ((h _).mp hz).1) uκ (ZFCModel.trans small sk) uk
  have n : ¬ V.sub V.omegaTwo B := fun bad =>
    smaller V.laws.omegaTwo_spec.1 V.laws.omegaTwo_spec.2.1 (ZFCModel.trans (sub_bound bad) bk)
  unfold Sets.sub at n
  obtain ⟨α,hα,nb⟩ := not_forall.mp n |>.imp fun _ => not_imp.mp
  exact ⟨α,hα,fun m => nb (ub _ m),fun n m => nb (tb _ ((h _).mpr ⟨hα,n,m⟩))⟩

def Avoids (V : ZFCModel.{0}) (x j e α : V.obj) : Prop :=
  ∀ r t, V.mem r x → V.mem t x →
    (∀ i, V.mem i j → (∀ n, i ≠ V.ordered α n) → V.app r i = V.app t i) →
      (V.mem r e ↔ V.mem t e)

theorem omitted_column {I F : V.obj} (fair : FairProduct V.toSets V.omegaTwo j x b ν)
    (si : V.sub I V.omegaOne) (m : V.Map F I b)
    (used : V.sub u V.omegaTwo) (small : V.AtMost u V.omegaOne) :
    ∃ α, V.mem α V.omegaTwo ∧ ¬ V.mem α u ∧
      ∀ i, V.mem i I → Avoids V x j (V.app F i) α := by
  have inf : V.InfiniteCard V.omegaOne := ⟨V.laws.omegaOne_spec.1,.inr V.laws.omegaOne_spec.2.1⟩
  have family (i) (hi : V.mem i I) : Supported V j x V.omegaOne (V.app F i) := by
    obtain ⟨s,sj,sw,c⟩ := ground_support (V := V) fair (m.2 i hi).1
    exact ⟨s,sj,ZFCModel.trans sw (sub_bound (inf.1.1.1 _ V.laws.omegaOne_spec.2.1)),c⟩
  obtain ⟨s,sj,sk,all⟩ := joint_support (V := V) inf si m family
  obtain ⟨z,hz,zu,no⟩ := free_column (V := V) sk used small
  refine ⟨z,hz,zu,?_⟩
  intro i hi r t rx tx agree
  apply all _ hi _ _ rx tx
  intro w y hw
  have eq := agree w (sj w hw) fun n e => no n (e ▸ hw)
  have rm := (fair.2.1 r).mp rx
  have tm := (fair.2.1 t).mp tx
  exact ⟨fun h => (eq.symm.trans (map_at rm h)) ▸ (tm.2 w (sj w hw)).2,
    fun h => (eq.trans (map_at tm h)) ▸ (rm.2 w (sj w hw)).2⟩

theorem set_column (fair : FairProduct V.toSets k j x b ν)
    (hi : V.mem i k) (hr : V.mem r x) (fy : V.Map y V.omega V.two) :
    ∃ t, V.mem t x ∧ (∀ n, V.mem n V.omega → V.app t (V.ordered i n) = V.app y n) ∧
      ∀ e, Avoids V x j e i → (V.mem r e ↔ V.mem t e) := by
  have rr := (fair.2.1 r).mp hr
  obtain ⟨R,hR⟩ := V.relate j V.two (push i (push y (V.env r)))
    (fun s => (∃ n, s 0 = V.ordered (s 2) n ∧ V.atPair (s 3) n (s 1)) ∨
      ((¬ ∃ n, s 0 = V.ordered (s 2) n) ∧ V.atPair (s 4) (s 0) (s 1))) (by int16410)
  obtain ⟨t,m,q⟩ := select hR (by
    intro z hz
    obtain ⟨a,n,_,hn,e⟩ := (fair.1 z).mp hz
    by_cases h : a = i
    · exact ⟨_,(fy.2 n hn).1,.inl ⟨n,h ▸ e,(fy.2 _ hn).2⟩⟩
    · refine ⟨_,(rr.2 z hz).1,.inr ⟨?_,(rr.2 z hz).2⟩⟩
      rintro ⟨l,g⟩
      exact h (ordered_inj (M := V) (e.symm.trans g)).1)
  have tx := (fair.2.1 t).mpr m
  refine ⟨t,tx,?_,?_⟩
  · intro n hn
    rcases q _ ((fair.1 _).mpr ⟨_,_,hi,hn,rfl⟩) with ⟨l,e,h⟩|⟨bad,_⟩
    · obtain rfl : n = l := (ordered_inj (M := V) e).2
      exact (map_at fy h).symm
    · exact (bad ⟨n,rfl⟩).elim
  · intro e he
    apply he r t hr tx
    intro z hz ne
    rcases q z hz with ⟨l,h,_⟩|⟨_,h⟩
    · exact (ne l h).elim
    · exact map_at rr h

end IU11121.Extension
