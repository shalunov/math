import ModelSeparation

/-! A transitive set containing an arbitrary object. The runs in this file
are internal finite graphs. External induction up to the model's omega
would not suffice for this purpose. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000
universe u
namespace IU16410.NameProof
variable (M : ZFCModel.{u})

def Run (e a n f : M.obj) : Prop :=
  (∀ z, M.atPair f e z ↔ z = a) ∧
  ∀ k, M.mem k n → ∀ l, l = M.succ k → ∀ z,
    M.atPair f l z ↔ ∃ x, M.atPair f k x ∧ z = M.sUnion x

def Stage (e a n : M.obj) : Prop :=
  (∃ f, Run M e a n f ∧ ∀ k z, M.atPair f k z → M.mem k n ∨ k = n) ∧
    ∃ y, ∀ g, Run M e a n g → ∀ z, M.atPair g n z ↔ z = y

def Value (e a n y : M.obj) : Prop :=
  ∃ g, Run M e a n g ∧ M.atPair g n y

variable {M}

theorem dRun (e a n f : Nat) :
    FO M (fun s => Run M (s e) (s a) (s n) (s f)) := by
  unfold Run
  repeat' first | apply dsuc | apply duni | apply dent | apply dmem | apply deq | apply dand | apply diff | apply dimp | apply dex | apply dall

theorem dStage : FO M (fun s => Stage M (s 1) (s 2) (s 0)) := by
  unfold Stage
  repeat' first | apply dRun | apply dent | apply dmem | apply deq | apply dand | apply dor | apply diff | apply dimp | apply dex | apply dall

theorem dValue : FO M (fun s => Value M (s 2) (s 3) (s 1) (s 0)) := by
  unfold Value
  repeat' first | apply dRun | apply dent | apply dand | apply dex

theorem stage_zero (a : M.obj) : Stage M M.empty a M.empty := by
  let f := M.singleton (M.ordered M.empty a)
  have h {x z} (h : M.atPair f x z) : x = M.empty ∧ z = a :=
    ordered_inj (M := M) (((M.laws.pair_spec _ _ _).mp h).elim id id)
  refine ⟨⟨f, ⟨?_, fun k hk => (M.laws.empty_spec k hk).elim⟩,
    fun _ _ hz => Or.inr (h hz).1⟩, a, fun _ hg => hg.1⟩
  intro z
  exact ⟨fun hz => (h hz).2, by rintro rfl; exact (M.laws.pair_spec _ _ _).mpr (.inl rfl)⟩

theorem run_prev {e a n f : M.obj} (h : Run M e a (M.succ n) f) : Run M e a n f :=
  ⟨h.1, fun k hk => h.2 k ((succ_spec (M := M) _ _).mpr (.inl hk))⟩

theorem stage_next {a n : M.obj} (H : Stage M M.empty a n) :
    Stage M M.empty a (M.succ n) := by
  obtain ⟨⟨f,hf,dom⟩,y,hy⟩ := H
  have hn : M.mem n (M.succ n) := (succ_spec (M := M) n n).mpr (.inr rfl)
  have he : M.empty ≠ M.succ n := fun h => M.laws.empty_spec n (h.symm ▸ hn)
  let g := M.sUnion (M.pair f (M.singleton (M.ordered (M.succ n) (M.sUnion y))))
  have add (k z) : M.atPair g k z ↔ M.atPair f k z ∨ k = M.succ n ∧ z = M.sUnion y := by
    rw [Sets.atPair, insert_spec (M := M)]
    exact or_congr Iff.rfl ⟨ordered_inj (M := M), by rintro ⟨rfl,rfl⟩; rfl⟩
  have same (k) (hk : k ≠ M.succ n) (z) : M.atPair g k z ↔ M.atPair f k z :=
    (add k z).trans (or_iff_left fun h => hk h.1)
  have last (z) : M.atPair g (M.succ n) z ↔ z = M.sUnion y := by
    rw [add]
    exact ⟨fun h => h.elim (fun h' => (not_self M _
      ((succ_spec (M := M) _ _).mpr (dom _ _ h'))).elim) And.right, fun h => .inr ⟨rfl,h⟩⟩
  refine ⟨⟨g, ⟨fun z => (same _ he z).trans (hf.1 z), ?_⟩, ?_⟩, M.sUnion y, ?_⟩
  · rintro k hk _ rfl z
    have hne : k ≠ M.succ n := fun e => not_self M _ (e ▸ hk)
    rcases (succ_spec (M := M) _ _).mp hk with hk | rfl
    · have hs : M.succ k ≠ M.succ n := by
        intro e
        have hh : M.mem n (M.succ k) := e.symm ▸ hn
        rcases (succ_spec (M := M) _ _).mp hh with hh | rfl
        · exact noCycle (M := M) hk hh
        · exact not_self M _ hk
      simp only [same _ hs, same _ hne, hf.2 k hk _ rfl]
    · simp only [last, same _ hne, hy f hf, exists_eq_left]
  · intro k z hz
    exact ((add k z).mp hz).elim (fun h => .inl ((succ_spec (M := M) _ _).mpr (dom k z h)))
      (fun h => .inr h.1)
  · intro F hF z
    simp only [hF.2 n hn _ rfl, hy F (run_prev hF), exists_eq_left]

theorem stages (a n : M.obj) (hn : M.mem n M.omega) : Stage M M.empty a n := by
  obtain ⟨b,hb⟩ := separate (dStage (M := M)) (push M.empty fun _ => a) M.omega
  have h (x) : M.mem x b ↔ M.mem x M.omega ∧ Stage M M.empty a x := hb x
  have hi : M.inductiveSet b := by
    refine ⟨(h _).mpr ⟨M.laws.infinity.1.1,stage_zero (M := M) _⟩, ?_⟩
    intro x hx
    exact (h _).mpr ⟨M.laws.infinity.1.2 x ((h x).mp hx).1, stage_next ((h x).mp hx).2⟩
  exact ((h _).mp (M.laws.infinity.2 _ hi n hn)).2

theorem transitive_hull (t : M.obj) : ∃ D, M.isTrans D ∧ M.mem t D := by
  let a := M.singleton t
  have total (n) (hn : M.mem n M.omega) : ∃! y, Value M M.empty a n y := by
    obtain ⟨⟨f,hf,_⟩,y,hy⟩ := stages (M := M) a n hn
    exact ⟨y, ⟨f,hf,(hy f hf _).mpr rfl⟩, by
      rintro z ⟨g,hg,hz⟩; exact (hy g hg z).mp hz⟩
  obtain ⟨S,hS⟩ := replaceSet (dValue (M := M)) (push M.empty fun _ => a) M.omega total
  have h (y) : M.mem y S ↔ ∃ n, M.mem n M.omega ∧ Value M M.empty a n y := hS y
  refine ⟨M.sUnion S, ?_, ?_⟩
  · intro x hx z hz
    obtain ⟨y,hy,hxy⟩ := (M.laws.union_spec _ _).mp hx
    obtain ⟨n,hn,hy'⟩ := (h y).mp hy
    have hs := M.laws.infinity.1.2 n hn
    obtain ⟨⟨g,hg,_⟩,_⟩ := stages (M := M) a _ hs
    obtain ⟨v,hv⟩ := (stages (M := M) a _ hn).2
    obtain ⟨f,hf,hyf⟩ := hy'
    have hyG := (hv g (run_prev hg) y).mpr ((hv f hf y).mp hyf)
    have hn' : M.mem n (M.succ n) := (succ_spec (M := M) _ _).mpr (.inr rfl)
    exact (M.laws.union_spec _ _).mpr ⟨M.sUnion y,
      (h _).mpr ⟨_,hs,g,hg,(hg.2 n hn' _ rfl _).mpr ⟨_,hyG,rfl⟩⟩,
      (M.laws.union_spec _ _).mpr ⟨x,hxy,hz⟩⟩
  · obtain ⟨f,hf,_⟩ := (stage_zero (M := M) a).1
    exact (M.laws.union_spec _ _).mpr ⟨a, (h a).mpr
      ⟨_,M.laws.infinity.1.1,f,hf,(hf.1 _).mpr rfl⟩,(M.laws.pair_spec _ _ _).mpr (.inl rfl)⟩

end IU16410.NameProof
