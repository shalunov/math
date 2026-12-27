import G8111Bridge

/-! The two given legal strategies determine each internally finite transcript by model induction. -/
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8111DC.TreeGame
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2300000
set_option maxRecDepth 4800
variable {Γ : Type u} {C : Ctx M Γ}
variable {a b c d : Γ → M.obj} {i j : Γ → N M}
variable {A B X Y Z f g h p s x y : M.obj} {n m k : N M}
variable {T U R : Tree M} {r : Prop} {q t : M.obj}


def moveAt (s t f : M.obj) (n : N M) :=
  if Turn True n then read M s f else read M t f

theorem moveD (s t : M.obj) (v : V C a) (u : Num C i) :
    V C (fun z => moveAt s t (a z) (i z)) :=
  V.ite (turnD True u) ((V.const s).rd v) ((V.const t).rd v)

theorem other_turn (n : N M) : Turn False n ↔ ¬ Turn True n := by
  simp only [Turn,iff_true,iff_false]

theorem chosen (l : Strategy T True s) (d : Strategy T False t)
    (a : M.mem f T.nodes) (b : Maps M n.v T.alphabet f) :
    M.mem (moveAt s t f n) T.alphabet ∧ M.mem (snoc f n (moveAt s t f n)) T.nodes := by
  have k : depth T f = n := b.length
  have h {r : Prop} {u : M.obj} (v : Strategy T r u) (z : Turn r n) :
      M.mem (read M u f) T.alphabet ∧ M.mem (snoc f n (read M u f)) T.nodes := by
    have e : M.mem f (turns T r M.omega) := by rw [turns_iff,k]; exact ⟨a,z,n.ok⟩
    exact ⟨v.1.2 f e,by rw [← k]; exact v.2 f e⟩
  unfold moveAt
  split
  next w => exact h l w
  next w => exact h d ((other_turn n).mpr w)

def Transcript (T : Tree M) (s t : M.obj) (n : N M) (f : M.obj) :=
  Maps M n.v T.alphabet f ∧ M.mem f T.nodes ∧
    ∀ j : N M, j < n → read M f j.v = moveAt s t (cut f j) j

theorem transcriptD (T : Tree M) (s t : M.obj) (u : Num C i) (v : V C a) :
    D C (fun z => Transcript T s t (i z) (a z)) := by
  apply D.and (mapsD u.v (V.const _) v)
  apply D.and (v.mem (V.const _))
  apply D.allN
  let j := Num.norm (V.last C)
  exact (j.lt u.up).imp ((v.up.rd j.v).eq (moveD s t (cutD v.up j) j))

theorem Transcript.shorten (a : Transcript T s t n f) (h : m ≤ n) :
    Transcript T s t m (cut f m) := by
  refine ⟨a.1.clip (sub_of_le h),T.closed f a.2.1 m (by rw [a.1.length]; exact h),fun i e => ?_⟩
  rw [cut_get _ e,a.2.2 i (tll e h),a.1.cut_cut (sub_of_le h) (le_of_lt e)]

theorem Transcript.extend (a : Transcript T s t n f)
    (l : Strategy T True s) (d : Strategy T False t) :
    Transcript T s t (S n) (snoc f n (moveAt s t f n)) := by
  obtain ⟨u,v⟩ := chosen l d a.2.1 a.1
  have b := a.1.snoc_map u
  refine ⟨b,v,fun i e => ?_⟩
  rcases ltS.mp e with rfl|w
  · rw [snoc_last,a.1.drop_snoc u]
  have h := b.cut_cut (sub_of_le (le_of_lt (next n))) (le_of_lt w)
  rw [a.1.drop_snoc u] at h
  rw [snoc_old _ _ w,a.2.2 i w,h]

theorem Transcript.factor (a : Transcript T s t (S n) f) :
    f = snoc (cut f n) n (moveAt s t (cut f n) n) := by
  have h := a.1.split (sub_of_le (refl (S n)))
  rwa [a.1.cut_self,a.2.2 n (next _)] at h

def playNode (T : Tree M) (s t : M.obj) (n : N M) :=
  pick M.empty (Transcript T s t n)

theorem playNodeD (T : Tree M) (s t : M.obj) (v : Num C i) :
    V C (fun z => playNode T s t (i z)) :=
  V.pick (r:=fun z => Transcript T s t (i z)) (V.const _)
    (transcriptD T s t v.up (V.last _))

theorem transcript_unique (T : Tree M) (s t : M.obj) (n : N M) :
    ∀ f g, Transcript T s t n f → Transcript T s t n g → f = g := by
  apply D.ind (r:=fun k => ∀ f g, Transcript T s t k f → Transcript T s t k g → f = g) _ _ _ n
  · apply D.all; apply D.all
    let v := (Num.norm (V.root M)).up.up
    let u := (V.last (base M)).up
    let w := V.last (base M).up
    exact (transcriptD T s t v u).imp ((transcriptD T s t v w).imp (u.eq w))
  · exact fun _ _ a b => a.1.extN b.1 fun i h => (lt0 i h).elim
  intro i ih f g a b
  have l := le_of_lt (next i)
  have k := ih _ _ (a.shorten l) (b.shorten l)
  exact a.factor.trans (by rw [k]; exact b.factor.symm)

theorem Transcript.eq (a : Transcript T s t n f) : playNode T s t n = f :=
  pick_spec a fun _ b => transcript_unique T s t n _ _ b a

theorem transcript (l : Strategy T True s) (d : Strategy T False t) (n : N M) :
    Transcript T s t n (playNode T s t n) := by
  apply D.ind (r:=fun k => Transcript T s t k (playNode T s t k)) _ _ _ n
  · let v := Num.norm (V.root M)
    exact transcriptD T s t v (playNodeD T s t v)
  · have a : Transcript T s t 0 M.empty :=
      ⟨root_map _ _,T.root,fun _ e => (lt0 _ e).elim⟩
    rwa [a.eq]
  intro k a
  have v := a.extend l d
  rw [v.eq]
  exact v

end IU8111DC.TreeGame
