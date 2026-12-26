import L821Measure

noncomputable section
namespace IU821Internal
open IUActualGroundForcing IUActualGroundForcing.Membership IU1082 ZFSet
open InvariantsUniversality.Chapter8.RawBudgetGame
open InvariantsUniversality.Chapter8.LocalSelection
open InvariantsUniversality.JPCube (Cantor fairHaar)
open Context
variable {M : Z} {z : ZFModel M}

variable {X Y W : Type} [GameData M X] [GameData M Y] [GameData M W]
open InvariantsUniversality.Chapter8.ClassHitTests
open scoped ENNReal

theorem IFun.diff {f g : X → ℕ} (a : IFun z f) (b : IFun z g) :
    IFun z (fun x => f x - g x) := by
  let i := IFun.snd z X ℕ
  apply IFun.unique z ((((b.up ℕ).add i).equal (a.up ℕ)).or
    (((a.lt b).up ℕ).and (i.equal (IFun.const z _ (0:ℕ)))))
  intro x j
  change g x + j = f x ∨ f x < g x ∧ j = 0 ↔ f x - g x = j
  omega

theorem IFun.listAppend {f g : X → List ℕ} (a : IFun z f) (b : IFun z g) :
    IFun z (fun x => f x ++ g x) := by
  let i := IFun.snd z X ℕ
  have c := IFun.cond (i.lt (a.len.up ℕ)) ((a.up ℕ).nth i)
    ((b.up ℕ).nth (i.diff (a.len.up ℕ)))
  have r := IFun.beforeOf (f:=fun x j =>
    if j < (f x).length then zeroGet (f x) j else zeroGet (g x) (j-(f x).length))
    c (a.len.add b.len)
  refine r.congr fun x => nth_eq.mp ⟨by simp,fun j h => ?_⟩
  refine digit_mem.mpr ⟨by simpa using h,?_⟩
  by_cases l : j < (f x).length
  · simp [l,List.getElem_append_left,zeroGet]
  · have e : j - (f x).length < (g x).length := by omega
    simp [l,List.getElem_append_right (le_of_not_gt l),zeroGet,e]

theorem IFun.asDigits {f : X → Word} (a : IFun z f) :
    IFun z (fun x => (f x).map Bool.toNat) := by
  apply IFun.unique z ((a.up (List ℕ)).taggable (IFun.snd z X (List ℕ)))
  exact fun _ _ => list_injective.eq_iff

theorem IFun.wordAppend {f g : X → Word} (a : IFun z f) (b : IFun z g) :
    IFun z (fun x => f x ++ g x) := by
  have h : IFun z (fun x => (f x ++ g x).map Bool.toNat) :=
    (a.asDigits.listAppend b.asDigits).congr fun _ => (List.map_append).symm
  apply IFun.unique z ((h.up Word).taggable (IFun.snd z X Word))
  exact fun _ _ => bitWord_inj.eq_iff

def block821 (k : ℕ) : Word :=
  if readWord k.unpair.1 = [] then [false] else readWord k.unpair.1

theorem block_pos (k : ℕ) : 0 < (block821 k).length := by
  unfold block821
  split
  · simp
  · exact List.length_pos_iff.mpr ‹_›

theorem block_enc (w : NonemptyWord) (j : ℕ) :
    block821 (Nat.pair (storeWord w.val) j) = w.val := by
  simp [block821,word_roundtrip,List.length_pos_iff.mp w.property]

theorem IFun.blockOf {f : X → ℕ} (a : IFun z f) :
    IFun z (fun x => block821 (f x)) := by
  let w := a.split.app1.asWord
  exact IFun.cond (w.equal (IFun.const z X ([] : Word))) (IFun.const z X [false]) w

def track (h : List ℕ) : Word := h.flatMap block821

@[simp] theorem track_append (h k : List ℕ) : track (h ++ k) = track h ++ track k := by
  simp [track]

@[simp] theorem track_singleton (i : ℕ) : track [i] = block821 i := by simp [track]

theorem track_len (h : List ℕ) : h.length ≤ (track h).length := by
  induction h with
  | nil => simp
  | cons k h ih =>
    change (k :: h).length ≤ (block821 k ++ track h).length
    simp only [List.length_cons,List.length_append]
    have := block_pos k
    omega

theorem track_mono {h k : List ℕ} (p : h.IsPrefix k) : (track h).IsPrefix (track k) := by
  obtain ⟨u,rfl⟩ := p
  exact ⟨track u,(track_append h u).symm⟩

theorem before_add (p : ℕ → ℕ) (i : ℕ) : before p (i+1) = before p i ++ [p i] := by
  rw [before,List.ofFn_succ_last]
  rfl

theorem before_all (w : List ℕ) : before (zeroGet w) w.length = w := by
  apply List.ext_getElem
  · simp [before]
  intro i _ _
  simp [before,zeroGet]

theorem IFun.tracked {f : X → List ℕ} (a : IFun z f) :
    IFun z (fun x => track (f x)) := by
  let t := IFun.snd z X (ℕ × Word)
  let i := t.app1
  let d := (a.up (ℕ × Word)).nth i
  have s := (i.add (IFun.const z _ (1:ℕ))).zip (t.app2.wordAppend d.blockOf)
  have r := IFun.iter (p:=fun x n => (n,track (before (zeroGet (f x)) n)))
    (IFun.const z X ((0:ℕ),([] : Word))) s (fun _ => rfl)
    (fun _ _ => by rw [before_add,track_append,track_singleton])
  exact (r.app2.comp ((IFun.id z X).zip a.len)).congr fun x => congrArg track (before_all (f x))

end IU821Internal

