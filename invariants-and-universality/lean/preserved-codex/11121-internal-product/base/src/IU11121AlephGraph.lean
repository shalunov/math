import IU11121Successor
/-! First-order partial enumerations of the infinite cardinals. No recursion
on the external membership relation of the model. -/
set_option maxHeartbeats 4000000
set_option maxRecDepth 2048
open IU16410 IU16410.CohenRealization IU16410.CohenRealization.Weak
namespace IU11121.Extension
variable {M : Sets.{0}}

def Run (M : Sets.{0}) (w f : M.obj) : Prop :=
  ∀ i c, M.atPair f i c → Infinite M w c ∧
    (∀ j, M.mem j i → ∃ d, M.atPair f j d) ∧
    ∀ d, (Infinite M w d ∧ M.mem d c) ↔ ∃ j, M.mem j i ∧ M.atPair f j d

def Value (M : Sets.{0}) (w i c : M.obj) : Prop :=
  ∃ f, Run M w f ∧ M.atPair f i c

theorem dRun (L : ValOperations M) (w f : Nat) :
    D M (fun s => Run M (s w) (s f)) := by
  unfold Run
  repeat first | apply dInfinite L | apply D.atom | apply D.atPair L | apply D.both |
    apply D.iff | apply D.imp | apply D.every | apply D.some

theorem dValue (L : ValOperations M) (w i c : Nat) :
    D M (fun s => Value M (s w) (s i) (s c)) :=
  D.some ((dRun L (w+1) 0).both (D.atPair L 0 (i+1) (c+1)))

theorem minimalIndex (L : Fragment M) {a : M.obj} (ha : M.Ordinal a)
    {P : M.obj → M.obj → Prop} (d : D M (fun s => P (s 1) (s 0)))
    (ind : ∀ i, M.mem i a → (∀ j, M.mem j i → P M.omega j) → P M.omega i) :
    ∀ i, M.mem i a → P M.omega i := by
  intro i ia
  by_contra bad
  obtain ⟨B,c⟩ := cut L a (env M.omega) _ d.neg
  have r (x) : M.mem x B ↔ M.mem x a ∧ ¬ P M.omega x := c x
  obtain ⟨x,hx,m⟩ := L.foundation B (nonempty_ne L ((r i).mpr ⟨ia,bad⟩))
  obtain ⟨xa,no⟩ := (r x).mp hx
  apply no
  apply ind x xa
  intro y yx
  by_contra n
  exact m y yx ((r y).mpr ⟨ha.1 x xa y yx,n⟩)

theorem succ_ord (L : Fragment M) {a : M.obj} (ha : M.Ordinal a) :
    M.Ordinal (M.succ a) := by
  refine ⟨?_,?_,?_⟩
  · intro x hx y hy
    apply (weak_mem_succ L _ _).mpr
    exact .inl (((weak_mem_succ L _ _).mp hx).elim (fun h => ha.1 x h y hy) (fun e => e ▸ hy))
  · intro x hx
    exact ((weak_mem_succ L _ _).mp hx).elim (ha.2.1 _) (fun e => e.symm ▸ ha.1)
  · intro x y hx hy
    rcases (weak_mem_succ L _ _).mp hx with xa|rfl <;>
      rcases (weak_mem_succ L _ _).mp hy with ya|rfl
    · exact ha.2.2 x y xa ya
    · exact .inr (.inl xa)
    · exact .inr (.inr ya)
    · exact .inl rfl

theorem unique_index (L : Fragment M) {a : M.obj} (ha : M.Ordinal a) :
    ∀ i, M.mem i a → ∀ c d, Value M M.omega i c → Value M M.omega i d → c = d := by
  let P := fun w i => ∀ c d, Value M w i c → Value M w i d → c = d
  have code : D M (fun s => P (s 1) (s 0)) := by
    unfold P
    repeat first | apply dValue L.toValOperations | apply D.equal | apply D.imp | apply D.every
  apply minimalIndex L ha (P := P) code
  intro i _ ih
  have no (c d) (ic : Value M M.omega i c) (id : Value M M.omega i d) : ¬ M.mem c d := by
    rintro cd
    obtain ⟨f,hf,fc⟩ := ic
    obtain ⟨g,hg,gd⟩ := id
    obtain ⟨j,ji,jc⟩ := ((hg i d gd).2.2 c).mp ⟨(hf i c fc).1,cd⟩
    obtain ⟨b,jb⟩ := (hf i c fc).2.1 j ji
    have e := ih _ ji b c ⟨f,hf,jb⟩ ⟨g,hg,jc⟩
    exact not_self L c (e ▸ (((hf i c fc).2.2 b).mpr ⟨j,ji,jb⟩).2)
  intro c d h k
  have n := no c d h k
  have m := no d c k h
  obtain ⟨f,hf,fc⟩ := h
  obtain ⟨g,hg,gd⟩ := k
  rcases weak_compare_ord L (hf i c fc).1.1.1 (hg i d gd).1.1.1 with e|e|e
  · exact e
  · exact (n e).elim
  · exact (m e).elim

theorem initial_segment (L : Fragment M) {a : M.obj} (ha : M.Ordinal a)
    {i c : M.obj} (ia : M.mem i a) (v : Value M M.omega i c) :
    M.InfiniteCard c ∧ ∀ d, (M.InfiniteCard d ∧ M.mem d c) ↔
      ∃ j, M.mem j i ∧ Value M M.omega j d := by
  obtain ⟨f,hf,fc⟩ := v
  obtain ⟨ic,tot,sm⟩ := hf i c fc
  refine ⟨ic,fun d => (sm d).trans ?_⟩
  constructor
  · rintro ⟨j,ji,jd⟩
    exact ⟨j,ji,f,hf,jd⟩
  · rintro ⟨j,ji,jd⟩
    obtain ⟨b,jb⟩ := tot _ ji
    have e := unique_index L ha _ (ha.1 i ia _ ji) b d ⟨f,hf,jb⟩ jd
    exact ⟨j,ji,e ▸ jb⟩

end IU11121.Extension
