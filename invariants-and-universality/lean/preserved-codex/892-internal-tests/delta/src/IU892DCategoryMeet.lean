import IU892DCategoryMiss

/-! Countable closure on every initial segment of the same prefix
graph. The induction predicate and its quantification over sequences
are formulas of the membership model. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000

open FirstOrder Language
namespace IU.SmallTests.CategoryPrefix
universe u v
variable {M : Type u} [L.Structure M] {α : Type v}
variable {w c J F A B s t U H d f i j k n m a b x y z u E l r p q P G R S Q W K g h v C T D' : M}

def LastEvent (b H P a n c w : M) : Prop :=
  ∀ x, x ∈ₘ b ↔ x ∈ₘ H ∧ Step P a x n c w

theorem lastD (b H P a n c w : α) :
    D fun e : α → M => LastEvent (e b) (e H) (e P) (e a) (e n) (e c) (e w) := by
  unfold LastEvent
  apply D.all; apply D.iff; apply D.atom; apply D.conj; apply D.atom; apply D.Step

theorem last_events (Z : ZF M) (hF : Graph F w) (P n c : M) :
    ∃ G, Graph G w ∧ ∀ i a b, Get F i a → Get G i b → LastStep b P a n c w := by
  obtain ⟨H,hH⟩ := Z.maps n c
  obtain ⟨G,hG,he⟩ := Grouped.build Z w (fun e => ∃ a, Get (e (par F)) (e fstV) a ∧
    LastEvent (e sndV) (e (par H)) (e (par P)) a (e (par n)) (e (par c)) (e (par w)))
    (by apply D.ex; apply D.conj; apply D.Get; apply lastD) (by
      intro i hi
      obtain ⟨a,ha⟩ := hF.2.1 _ hi
      obtain ⟨b,hb⟩ := Z.cut H (fun e => Step (e (param P)) (e (param a))
        (e arg) (e (param n)) (e (param c)) (e (param w))) (by apply D.Step)
      change LastEvent b H P a n c w at hb
      refine ⟨b,⟨a,ha,hb⟩,?_⟩
      rintro b' ⟨a',ha',hb'⟩
      have e := hF.2.2 _ _ _ ha' ha
      subst a'
      exact Z.ext fun x => (hb' x).trans (hb x).symm)
  change ∀ i b, Get G i b → ∃ a, Get F i a ∧ LastEvent b H P a n c w at he
  refine ⟨G,hG,fun i a b ha hb x hx => ?_⟩
  obtain ⟨a',ha',h⟩ := he i b hb
  have e := hF.2.2 _ _ _ ha' ha
  subst a'
  exact (h x).trans ⟨And.right,fun g => ⟨(hH x).mpr hx,g⟩⟩

def Meets (P n c w : M) : Prop :=
  ∀ F, Graph F w → (∀ i a, Get F i a → Large P n a c w) →
    ∃ b, Large P n b c w ∧ ∀ x, MapTo x n c → x ∈ₘ b → ∀ i a, Get F i a → x ∈ₘ a

theorem meetsD (P n c w : α) :
    D fun e : α → M => Meets (e P) (e n) (e c) (e w) := by
  unfold Meets
  apply D.all; apply D.imp; apply D.Graph; apply D.imp
  · apply D.all; apply D.all; apply D.imp; apply D.Get; apply D.Large
  apply D.ex; apply D.conj; apply D.Large
  apply D.all; apply D.imp; apply D.MapTo; apply D.imp; apply D.atom
  apply D.all; apply D.all; apply D.imp; apply D.Get; apply D.atom

theorem meet_successor (Z : ZF M) (hw : Omega w) (hP : Graph P l)
    (hq : Get P n q) (closed : Closes q c w) (hn : n ∈ₘ w) (hm : Succ m n)
    (ih : Meets P n c w) : Meets P m c w := by
  intro F hF hl
  obtain ⟨G,hG,hstep⟩ := last_events Z hF P n c
  obtain ⟨b,hb,common⟩ := ih G hG (by
    intro i a ha
    obtain ⟨v,hv⟩ := hF.2.1 i (hG.domain ha)
    exact (large_succ Z hw hn hm (hstep _ _ _ hv ha)).mp (hl _ _ hv))
  obtain ⟨H,hH⟩ := Z.maps m c
  obtain ⟨B,hB⟩ := Z.cut H (fun e => ∀ i a, Get (e (param F)) i a → e arg ∈ₘ a)
    (by apply D.all; apply D.all; apply D.imp; apply D.Get; apply D.atom)
  have read (r : M) (hr : MapTo r m c) : r ∈ₘ B ↔ ∀ i a, Get F i a → r ∈ₘ a :=
    (hB r).trans ⟨And.right,fun g => ⟨(hH r).mpr hr,g⟩⟩
  obtain ⟨u,hu⟩ := Z.lastStep P B n c w
  refine ⟨B,(large_succ Z hw hn hm hu).mpr (large_mono Z hw hn hb ?_),
    fun r hr => (read r hr).mp⟩
  intro x hx hxb
  refine (hu x hx).mpr (step_meet Z hw hP hq closed hm hF hx ?_ read)
  intro i a ha
  obtain ⟨v,hv⟩ := hG.2.1 _ (hF.domain ha)
  exact (hstep i a v ha hv x hx).mp (common x hx hxb i v hv)

theorem initial_meet (Z : ZF M) (hw : Omega w) (hP : Graph P l)
    (closed : ∀ i q, Get P i q → Closes q c w) (hn : n ∈ₘ w) (hsub : Sub n l) :
    Meets P n c w := by
  refine hw.induct Z (fun e => Sub (e arg) (e (param l)) →
    Meets (e (param P)) (e arg) (e (param c)) (e (param w))) ?_ ?_ ?_ n hn hsub
  · apply D.imp; apply D.sub; apply meetsD
  · intro i hi _ F _ h
    obtain ⟨b,hb⟩ := Z.sing i
    refine ⟨b,(large_empty Z hi).mpr ((hb i).mpr rfl),fun x _ hx j a ha => ?_⟩
    have e := (hb x).mp hx
    subst x
    exact (large_empty Z hi).mp (h j a ha)
  · intro i j hi hj ih hsl
    obtain ⟨q,hq⟩ := hP.2.1 i (hsl i (BM.succ_hit hj))
    exact meet_successor Z hw hP hq (closed i q hq) hi hj
      (ih (BM.sub_trans (BM.succ_le hj) hsl))

#check last_events
#check initial_meet
#print axioms lastD
#print axioms last_events
#print axioms meetsD
#print axioms meet_successor
#print axioms initial_meet
end IU.SmallTests.CategoryPrefix
