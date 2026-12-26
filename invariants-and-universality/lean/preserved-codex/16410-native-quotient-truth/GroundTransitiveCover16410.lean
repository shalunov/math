import GroundCheckCoherence16410

/-! Ground-only import adapter for the checked transitive hull proof in
GroundClosure.lean, original Git blob 0707770a2031a23667054c7e45af18540440b6ba.
The original finite internal run argument is retained. Its formula and
elementary set operations are rebound to the existing narrow ground
language; no §16.4.12 trace or ordinal-forcing chain is rebuilt. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1500000

universe u
namespace IU16410.CohenRealization.Cover
open ZFCModel
private theorem dUnion (M : ZFCModel.{u}) (i j : Nat) :
    D M (fun s => s i = M.sUnion (s j)) := by
  have h : D M (fun s => ∀ x, M.mem x (s i) ↔ ∃ y, M.mem y (s j) ∧ M.mem x y) := by int16410
  exact h.congr (fun s => ⟨fun e => M.laws.ext _ _ fun x => (e x).trans (M.laws.union_spec _ _).symm,
    fun e x => e.symm ▸ M.laws.union_spec _ x⟩)

macro "ground_cover16410" : tactic => `(tactic|
  repeat first | apply D.succEq | apply dUnion | apply D.atPair | apply D.atom | apply D.equal | apply D.both | apply D.iff | apply D.imp | apply D.some | apply D.every)

private theorem no_cycle {M : ZFCModel.{u}} {x y : M.obj} (xy : M.mem x y) (yx : M.mem y x) :
    False := by
  have xx := (M.laws.pair_spec x y x).mpr (.inl rfl)
  obtain ⟨z,hz,small⟩ := M.laws.foundation (M.pair x y) (nonempty_set xx)
  rcases (M.laws.pair_spec _ _ _).mp hz with e|e
  · subst z
    exact small y yx ((M.laws.pair_spec _ _ _).mpr (.inr rfl))
  · subst z
    exact small x xy xx

private theorem replaceSet {M : ZFCModel.{u}} {P : (Nat → M.obj) → Prop} (d : D M P)
    (s : Nat → M.obj) (A : M.obj)
    (total : ∀ x, M.mem x A → ∃! y, P (push y (push x s))) :
    ∃ B, ∀ y, M.mem y B ↔ ∃ x, M.mem x A ∧ P (push y (push x s)) := by
  obtain ⟨φ,code⟩ := d
  obtain ⟨B,read⟩ := M.laws.replacement φ s A (by
    intro x hx
    obtain ⟨y,h,only⟩ := total x hx
    exact ⟨y,(code _).mpr h,fun z p => only z ((code _).mp p)⟩)
  exact ⟨B,fun y => (read y).trans (exists_congr fun x => and_congr_right fun _ => code _)⟩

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
    D M (fun s => Run M (s e) (s a) (s n) (s f)) := by
  unfold Run
  ground_cover16410

theorem dStage : D M (fun s => Stage M (s 1) (s 2) (s 0)) := by
  unfold Stage
  repeat first | apply dRun | apply D.atPair | apply D.atom | apply D.equal | apply D.both | apply D.either |
                 apply D.iff | apply D.imp | apply D.some | apply D.every

theorem dValue : D M (fun s => Value M (s 2) (s 3) (s 1) (s 0)) := by
  unfold Value
  repeat first | apply dRun | apply D.atPair | apply D.both | apply D.some

theorem stage_zero (a : M.obj) : Stage M M.empty a M.empty := by
  let f := M.singleton (M.ordered M.empty a)
  have h {x z} (h : M.atPair f x z) : x = M.empty ∧ z = a :=
    ordered_inj (M := M) (((M.laws.pair_spec _ _ _).mp h).elim id id)
  refine ⟨⟨f, ⟨?_, fun k hk => (M.laws.empty_spec k hk).elim⟩,
    fun _ _ hz => Or.inr (h hz).1⟩, a, fun _ hg => hg.1⟩
  intro z
  exact ⟨fun hz => (h hz).2, by rintro rfl; exact (M.laws.pair_spec _ _ _).mpr (.inl rfl)⟩

theorem run_prev {e a n f : M.obj} (h : Run M e a (M.succ n) f) : Run M e a n f :=
  ⟨h.1, fun k hk => h.2 k ((M.mem_succ _ _).mpr (.inl hk))⟩

theorem stage_next {a n : M.obj} (H : Stage M M.empty a n) :
    Stage M M.empty a (M.succ n) := by
  obtain ⟨⟨f,hf,dom⟩,y,hy⟩ := H
  have hn : M.mem n (M.succ n) := (M.mem_succ n n).mpr (.inr rfl)
  have he : M.empty ≠ M.succ n := fun h => M.laws.empty_spec n (h.symm ▸ hn)
  let g := M.adjoin f (M.ordered (M.succ n) (M.sUnion y))
  have add (k z) : M.atPair g k z ↔ M.atPair f k z ∨ k = M.succ n ∧ z = M.sUnion y := by
    change M.mem (M.ordered k z) (M.adjoin f (M.ordered (M.succ n) (M.sUnion y))) ↔ _
    rw [M.adjoin_iff]
    exact or_congr Iff.rfl ⟨ordered_inj (M := M), by rintro ⟨rfl,rfl⟩; rfl⟩
  have same (k) (hk : k ≠ M.succ n) (z) : M.atPair g k z ↔ M.atPair f k z :=
    (add k z).trans (or_iff_left fun h => hk h.1)
  have last (z) : M.atPair g (M.succ n) z ↔ z = M.sUnion y := by
    rw [add]
    exact ⟨fun h => h.elim (fun h' => (not_self M _
      ((M.mem_succ _ _).mpr (dom _ _ h'))).elim) And.right, fun h => .inr ⟨rfl,h⟩⟩
  refine ⟨⟨g, ⟨fun z => (same _ he z).trans (hf.1 z), ?_⟩, ?_⟩, M.sUnion y, ?_⟩
  · rintro k hk _ rfl z
    have hne : k ≠ M.succ n := fun e => not_self M _ (e ▸ hk)
    rcases (M.mem_succ _ _).mp hk with hk | rfl
    · have hs : M.succ k ≠ M.succ n := by
        intro e
        have hh : M.mem n (M.succ k) := e.symm ▸ hn
        rcases (M.mem_succ _ _).mp hh with hh | rfl
        · exact no_cycle (M := M) hk hh
        · exact not_self M _ hk
      simp only [same _ hs, same _ hne, hf.2 k hk _ rfl]
    · simp only [last, same _ hne, hy f hf, exists_eq_left]
  · intro k z hz
    exact ((add k z).mp hz).elim (fun h => .inl ((M.mem_succ _ _).mpr (dom k z h)))
      (fun h => .inr h.1)
  · intro F hF z
    simp only [hF.2 n hn _ rfl, hy F (run_prev hF), exists_eq_left]

theorem stages (a n : M.obj) (hn : M.mem n M.omega) : Stage M M.empty a n := by
  obtain ⟨b,hb⟩ := M.cut M.omega (push M.empty fun _ => a) _ (dStage (M := M))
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
    have hn' : M.mem n (M.succ n) := (M.mem_succ _ _).mpr (.inr rfl)
    exact (M.laws.union_spec _ _).mpr ⟨M.sUnion y,
      (h _).mpr ⟨_,hs,g,hg,(hg.2 n hn' _ rfl _).mpr ⟨_,hyG,rfl⟩⟩,
      (M.laws.union_spec _ _).mpr ⟨x,hxy,hz⟩⟩
  · obtain ⟨f,hf,_⟩ := (stage_zero (M := M) a).1
    exact (M.laws.union_spec _ _).mpr ⟨a, (h a).mpr
      ⟨_,M.laws.infinity.1.1,f,hf,(hf.1 _).mpr rfl⟩,(M.laws.pair_spec _ _ _).mpr (.inl rfl)⟩

end IU16410.CohenRealization.Cover

namespace IU16410.CohenRealization

theorem ground_transitive_cover (V : ZFCModel.{0}) : TransitiveCover V :=
  fun a => Cover.transitive_hull (M := V) a

end IU16410.CohenRealization

#print axioms IU16410.CohenRealization.Cover.transitive_hull
#print axioms IU16410.CohenRealization.ground_transitive_cover
