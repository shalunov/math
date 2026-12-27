import IU11122BinaryRun

set_option maxHeartbeats 14000000
set_option maxRecDepth 5000
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU11121.Forcing IU11121.Extension IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h o z μ ν : V.obj}
variable {A B C D E F K M L Q T X Y Z U H S W I J R₀ τ σ eMap : V.obj}
variable {m α β δ γ π ρ θ : V.obj} {A₀ B₀ C₀ D₀ M₀ N₀ : N V}

def Match2 (V : ZFCModel.{0}) (x y n : V.obj) :=
  ∀ i, V.mem i n → (Dig V x i ↔ Dig V y i)

theorem dMatch2 (V : ZFCModel.{0}) (x y n : Nat) :
    V.D (fun z => Match2 V (z x) (z y) (z n)) := by
  unfold Match2
  repeat' first | apply dDig | apply D.atom | apply D.iff | apply D.imp | apply D.every

theorem match_next (V : ZFCModel.{0}) (x y i : V.obj) :
    Match2 V x y (V.succ i) ↔ Match2 V x y i ∧ (Dig V x i ↔ Dig V y i) :=
  ⟨fun h => ⟨fun _ m => h _ ((V.mem_succ _ _).mpr (.inl m)),
    h i ((V.mem_succ _ _).mpr (.inr rfl))⟩,
    fun ⟨p,q⟩ _ m => ((V.mem_succ _ _).mp m).elim (p _) (fun e => e.symm ▸ q)⟩

theorem child_lt (h : A₀ < B₀) : A₀+A₀+1 < B₀+B₀ := by
  rw [add_assoc]
  exact add_lt_add_of_lt_of_le h (step_le.mpr h)

theorem digit_le (hf : BinaryRun V x f) (i : N V) :
    digitNum hf i + digitNum hf i ≤ digitNum hf (i+1) ∧
      digitNum hf (i+1) ≤ digitNum hf i + digitNum hf i + 1 := by
  rcases digit_step hf i with ⟨_,e⟩|⟨_,e⟩ <;> rw [e]
  · exact ⟨(plus_incr _ N.one_pos).le,le_rfl⟩
  · exact ⟨le_rfl,(plus_incr _ N.one_pos).le⟩

theorem digit_compare (hf : BinaryRun V x f) (hg : BinaryRun V y g) (i : N V)
    (l : digitNum hf i < digitNum hg i) : digitNum hf (i+1) < digitNum hg (i+1) :=
  (digit_le hf i).2.trans_lt ((child_lt l).trans_le (digit_le hg i).1)

theorem digit_next_eq (hf : BinaryRun V x f) (hg : BinaryRun V y g) (i : N V) :
    digitNum hf (i+1) = digitNum hg (i+1) ↔
    digitNum hf i = digitNum hg i ∧ (Dig V x i.val ↔ Dig V y i.val) := by
  have prev (e : digitNum hf (i+1) = digitNum hg (i+1)) : digitNum hf i = digitNum hg i :=
    le_antisymm (le_of_not_gt fun l => (digit_compare hg hf i l).ne e.symm)
      (le_of_not_gt fun l => (digit_compare hf hg i l).ne e)
  constructor
  · intro e
    refine ⟨prev e,?_⟩
    rcases digit_step hf i with ⟨m,r⟩|⟨m,r⟩ <;> rcases digit_step hg i with ⟨n,s⟩|⟨n,s⟩
    · exact iff_of_true m n
    · have h := prev e
      rw [r,s,h] at e
      exact ((plus_incr _ N.one_pos).ne' e).elim
    · have h := prev e
      rw [r,s,h] at e
      exact ((plus_incr _ N.one_pos).ne e).elim
    · exact iff_of_false m n
  rintro ⟨p,q⟩
  rcases digit_step hf i with ⟨m,r⟩|⟨m,r⟩ <;> rcases digit_step hg i with ⟨n,s⟩|⟨n,s⟩
  · rw [r,s,p]
  · exact (n (q.mp m)).elim
  · exact (m (q.mpr n)).elim
  · rw [r,s,p]

theorem prefix_iff (hf : BinaryRun V x f) (hg : BinaryRun V y g) (i : N V) :
    Match2 V x y i.val ↔ digitNum hf i = digitNum hg i := by
  have ind := V.induct (push x (push y (push f (V.env g)))) (fun z =>
    Match2 V (z 1) (z 2) (z 0) ↔ ∃ a, V.atPair (z 3) (z 0) a ∧ V.atPair (z 4) (z 0) a)
    (by apply D.iff (dMatch2 V 1 2 0); int16410)
  have eq (n : N V) : (∃ a, V.atPair f n.val a ∧ V.atPair g n.val a) ↔
      digitNum hf n = digitNum hg n := by
    constructor
    · rintro ⟨a,u,v⟩
      exact N.ext ((map_at hf.1 u).trans (map_at hg.1 v).symm)
    intro e
    have h : V.app f n.val = V.app g n.val := congrArg N.val e
    exact ⟨_,(hf.1.2 _ n.num).2,h.symm ▸ (hg.1.2 _ n.num).2⟩
  refine Iff.trans (ind ?_ ?_ _ i.num) (eq i)
  · exact iff_of_true (fun _ m => (V.laws.empty_spec _ m).elim) ⟨_,hf.2.1,hg.2.1⟩
  intro n mn ih
  let a : N V := ⟨n,mn⟩
  have h := (match_next V x y n).trans
    ((and_congr (ih.trans (eq a)) Iff.rfl).trans ((digit_next_eq hf hg a).symm.trans (eq (a+1)).symm))
  rw [next_val] at h
  exact h

theorem digit_bound (hf : BinaryRun V x f) (hd : Dyadic V d) (i : N V) :
    digitNum hf i < hd.width i := by
  have ind := V.induct (push f (V.env d)) (fun z =>
    ∃ a b, V.atPair (z 1) (z 0) a ∧ V.atPair (z 2) (z 0) b ∧ V.mem a b) (by int16410)
  have test (n : N V) : (∃ a b, V.atPair f n.val a ∧ V.atPair d n.val b ∧ V.mem a b) ↔
      digitNum hf n < hd.width n := by
    constructor
    · rintro ⟨_,_,h,k,m⟩
      rw [← map_at hf.1 h,← map_at hd.map k] at m
      exact N.lt.mpr m
    exact fun l => ⟨_,_,(hf.1.2 _ n.num).2,(hd.map.2 _ n.num).2,N.lt.mp l⟩
  apply (test i).mp
  refine ind ?_ ?_ _ i.num
  · apply (test 0).mpr
    rw [digit_start,hd.start]; exact N.one_pos
  intro n mn ih
  let a : N V := ⟨n,mn⟩
  have l := (digit_le hf a).2.trans_lt (child_lt ((test a).mp ih))
  rw [← hd.step] at l
  have h := (test (a+1)).mpr l
  rw [next_val] at h
  exact h

end
end IU11122
