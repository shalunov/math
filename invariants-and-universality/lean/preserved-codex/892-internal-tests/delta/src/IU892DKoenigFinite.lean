import IU892DBranch

/-! A finite union of bounded families of extensions is bounded in
the model. Induct on the actual ordinal bounding the next digit. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000

open FirstOrder Language
namespace IU.SmallTests.Koenig
universe u v
variable {M : Type u} [L.Structure M] {α : Type v}
variable {w q i j f a b m n : M}

theorem above_two (Z : ZF M) (hw : Omega w) (hi : i ∈ₘ w) (hn : n ∈ₘ w) :
    ∃ m, m ∈ₘ w ∧ i ∈ₘ m ∧ n ∈ₘ m := by
  rcases hw.trichotomy Z hi hn with h | h | h
  · obtain ⟨m,hm⟩ := Z.succ n
    exact ⟨m,hw.1.2 n m hn hm,BM.succ_le hm i h,BM.succ_hit hm⟩
  · subst i
    obtain ⟨m,hm⟩ := Z.succ n
    exact ⟨m,hw.1.2 n m hn hm,BM.succ_hit hm,BM.succ_hit hm⟩
  · obtain ⟨m,hm⟩ := Z.succ i
    exact ⟨m,hw.1.2 i m hi hm,BM.succ_hit hm,BM.succ_le hm n h⟩

def LongMove (q w f i a n : M) : Prop :=
  ∃ j g, j ∈ₘ w ∧ n ∈ₘ j ∧ MapTo g w w ∧ Get q j g ∧ AgreeBefore f g i ∧ Get g i a

theorem longD (q w f i a n : α) :
    D fun e : α → M => LongMove (e q) (e w) (e f) (e i) (e a) (e n) := by
  unfold LongMove
  apply D.ex; apply D.ex; apply D.conj; apply D.atom; apply D.conj; apply D.atom
  apply D.conj; apply D.MapTo; apply D.conj; apply D.Get; apply D.conj; apply D.AgreeBefore
  apply D.Get

theorem long_down (Z : ZF M) (hw : Omega w) (hn : n ∈ₘ m) (h : LongMove q w f i a m) :
    LongMove q w f i a n := by
  obtain ⟨j,g,hj,hm,hg⟩ := h
  exact ⟨j,g,hj,hw.transitive Z hj m hm n hn,hg⟩

def LiveBelow (q w f i b : M) : Prop :=
  ∀ n, n ∈ₘ w → ∃ a, a ∈ₘ b ∧ LongMove q w f i a n

theorem belowD (q w f i b : α) :
    D fun e : α → M => LiveBelow (e q) (e w) (e f) (e i) (e b) := by
  unfold LiveBelow
  apply D.all; apply D.imp; apply D.atom; apply D.ex; apply D.conj; apply D.atom; apply longD

theorem finite_move (Z : ZF M) (hw : Omega w) (hb : b ∈ₘ w) (h : LiveBelow q w f i b) :
    ∃ a, a ∈ₘ b ∧ ∀ n, n ∈ₘ w → LongMove q w f i a n := by
  refine hw.induct Z (fun e =>
    LiveBelow (e (param q)) (e (param w)) (e (param f)) (e (param i)) (e arg) →
      ∃ a, a ∈ₘ e arg ∧ ∀ n, n ∈ₘ e (param w) →
        LongMove (e (param q)) (e (param w)) (e (param f)) (e (param i)) a n)
    ?_ ?_ ?_ b hb h
  · apply D.imp; apply belowD; apply D.ex; apply D.conj; apply D.atom
    apply D.all; apply D.imp; apply D.atom; apply longD
  · intro z hz hl
    obtain ⟨k,_,hk⟩ := hw.1.1
    obtain ⟨a,ha,_⟩ := hl k hk
    exact (hz a ha).elim
  · intro c d _ hd ih hl
    by_cases he : ∃ n, n ∈ₘ w ∧ ¬ LongMove q w f i c n
    · obtain ⟨n,hn,hno⟩ := he
      have hc : LiveBelow q w f i c := by
        intro k hk
        obtain ⟨m,hm,hk',hn'⟩ := above_two Z hw hk hn
        obtain ⟨a,ha,ha'⟩ := hl m hm
        rcases (hd a).mp ha with h' | h'
        · exact ⟨a,h',long_down Z hw hk' ha'⟩
        · subst a
          exact (hno (long_down Z hw hn' ha')).elim
      obtain ⟨a,ha,ha'⟩ := ih hc
      exact ⟨a,BM.succ_le hd a ha,ha'⟩
    · exact ⟨c,BM.succ_hit hd,fun n hn =>
        Classical.byContradiction fun bad => he ⟨n,hn,bad⟩⟩

#check finite_move
#print axioms above_two
#print axioms longD
#print axioms long_down
#print axioms belowD
#print axioms finite_move
end IU.SmallTests.Koenig
