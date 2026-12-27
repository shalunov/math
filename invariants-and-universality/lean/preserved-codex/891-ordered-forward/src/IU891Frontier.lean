import IU891Partials

/-! Comparing source and target prefixes at a cut between target blocks. -/
open IU16410 IU823FO IU881 Classical
open IU882 (Ultra Big big_congr)
open IU881.Freeze
noncomputable section
namespace IU891.Ordered
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ} {n i j k l : N M}
variable {p q x y B C E I a b R s t : M.obj} {W T : Word M} {w : Table M}
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 6000

def CompleteAt (T : Word M) (R C : M.obj) (j k : N M) :=
  (M.mem j.v T.tags → ∀ t, M.mem t (T.rows j) → whichBlock R j t < k) ∧
  (¬ M.mem j.v T.tags → whichCat C j < k)

def Before (T : Word M) (R C : M.obj) (j k : N M) :=
  ∀ i, i < j → CompleteAt T R C i k

def Ready (T : Word M) (R C : M.obj) (j k : N M) :=
  j < T.n → (M.mem j.v T.tags → ∀ t, M.mem t (T.rows j) → k ≤ whichBlock R j t) ∧
    (¬ M.mem j.v T.tags → k ≤ whichCat C j)

def AlignedPrefix (T : Word M) (R C : M.obj) (j : N M) (p q : M.obj) :=
  ∀ i, i < j → read M q i.v = newBlock T R C p i

theorem beforeD (T : Word M) (R C : M.obj) {a b : Γ → N M} (d : Num A a) (e : Num A b) :
    D A (fun z => Before T R C (a z) (b z)) := by
  apply D.allN
  have i := Num.norm (V.last A)
  have tag := i.v.mem (V.const T.tags)
  apply D.imp (i.lt d.up)
  apply D.and
  · apply D.imp tag
    apply D.all
    apply D.imp ((V.last _).mem ((V.const T.indices).rd i.up.v))
    exact (Num.norm (IU881.firstV ((V.const R).rd (i.up.v.ord (V.last _))))).lt e.up.up
  · exact tag.neg.imp ((Num.norm ((V.const C).rd i.v)).lt e.up)

theorem readyD (T : Word M) (R C : M.obj) {a b : Γ → N M} (d : Num A a) (e : Num A b) :
    D A (fun z => Ready T R C (a z) (b z)) := by
  have tag := d.v.mem (V.const T.tags)
  apply D.imp (d.lt (Num.const _))
  apply D.and
  · apply D.imp tag
    apply D.all
    apply D.imp ((V.last _).mem ((V.const T.indices).rd d.up.v))
    exact e.up.le (Num.norm (IU881.firstV ((V.const R).rd (d.up.v.ord (V.last _)))))
  · exact tag.neg.imp (e.le (Num.norm ((V.const C).rd d.v)))

theorem alignedD (T : Word M) (R C : M.obj) {a : Γ → N M} {p q : Γ → M.obj}
    (d : Num A a) (e : V A p) (g : V A q) :
    D A (fun z => AlignedPrefix T R C (a z) (p z) (q z)) := by
  apply D.allN
  have i := Num.norm (V.last A)
  exact (i.lt d.up).imp ((g.up.rd i.v).eq (newBlockV T R C e.up i))

theorem Before.later (b : Before T R C j k) (e : k ≤ l) : Before T R C j l :=
  fun i h => ⟨fun t _ m => tll ((b i h).1 t _ m) e,fun t => tll ((b i h).2 t) e⟩

theorem Before.adjoin (b : Before T R C j k) (e : CompleteAt T R C j k) :
    Before T R C (S j) k := by
  intro i h
  rcases ltS.mp h with rfl|u
  · exact e
  · exact b _ u

theorem complete_read (h : CompleteAt T R C j k)
    (e : ∀ i, i < k → read M p i.v = read M q i.v) :
    newBlock T R C p j = newBlock T R C q j := by
  unfold newBlock
  split
  next b =>
    apply graphs_equal (newRowV _ _ (V.const _) (Num.const _) (V.root M))
      (newRowV _ _ (V.const _) (Num.const _) (V.root M))
    intro t ht
    unfold newRow
    rw [e _ (h.1 b t ht)]
  next b => exact e _ (h.2 b)

theorem aligned_more (b : Before T R C j k) (a : AlignedPrefix T R C j p q) (x : M.obj) :
    AlignedPrefix T R C j (snoc k p x) q :=
  fun i hi => (a _ hi).trans (complete_read (b i hi)
    (fun _ l => (snoc_read _ _ l).symm))

theorem aligned_extend (a : AlignedPrefix T R C j p q) (e : x = newBlock T R C p j) :
    AlignedPrefix T R C (S j) p (snoc j q x) := by
  intro i hi
  rcases ltS.mp hi with rfl|l
  · rw [snoc_last,e]
  · rw [snoc_read _ _ l]
    exact a _ l

theorem complete_mem (m : Matching W T R C) (h : j < T.n) (d : CompleteAt T R C j k)
    (l : k ≤ W.n) (hp : At W.w k p) : M.mem (newBlock T R C p j) (space T.w j) := by
  obtain ⟨q,hq,e⟩ := (suffix_ultra W.valid l hp).witness (suffix_fixed W.valid l hp)
  rw [complete_read (p:=p) (q:=q) d (fun _ hi => by rw [← e,trunc_read _ hi])]
  exact output_block m ((mem_tuples W.w _ _).mp hq) h

def Relates (W T : Word M) (R C B E : M.obj) (j : N M) :=
  ∀ k, k ≤ W.n → Before T R C j k → Ready T R C j k →
    ∀ p, At W.w k p → ∀ q, At T.w j q → AlignedPrefix T R C j p q →
      (Holds W.w W.n B k p ↔ Holds T.w T.n E j q)

theorem relatesD (W T : Word M) (R C B E : M.obj) {a : Γ → N M} (d : Num A a) :
    D A (fun z => Relates W T R C B E (a z)) := by
  apply D.allN
  have k := Num.norm (V.last A)
  apply D.imp (k.le (Num.const _))
  apply D.imp (beforeD T R C d.up k)
  apply D.imp (readyD T R C d.up k)
  apply D.all
  apply D.imp (atD W.w k.up (V.last _))
  apply D.all
  apply D.imp (atD T.w d.up.up.up (V.last _))
  apply D.imp (alignedD T R C d.up.up.up (V.last A.up).up (V.last _))
  exact (holdsD W.w (Num.const W.n) (V.const B) k.up.up (V.last A.up).up).iff
    (holdsD T.w (Num.const T.n) (V.const E) d.up.up.up (V.last _))

end IU891.Ordered
