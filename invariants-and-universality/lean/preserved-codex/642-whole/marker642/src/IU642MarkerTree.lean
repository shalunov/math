import IU642MarkerCover

open IU16410
noncomputable section
namespace IU823FO.CM642
universe u v
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
variable {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M}

def markerEnd (n d : N M) := crossing n (markerStart n d)
def suffix (r : Real M) (n d : N M) := filler r n (markerEnd n d)
def region (n d i : N M) := markerStart n d ≤ i ∧ i < markerEnd n d

def cell (r : Real M) (n d b i : N M) :=
  if i < markerStart n d then 0 else
    if i < markerEnd n d then b else look (suffix r n d) i

def blockWord (r : Real M) (n d b : N M) :=
  tab (lo (suffix r n d)) (cell r n d b)

def branchWord (r x : Real M) := iter 0 (fun i w =>
  put w (blockWord r i (lo w) (bit x i)))

def ends (r : Real M) (n : N M) := lo (branchWord r (blank M) n)
def markerTable (r : Real M) (w : N M) := branchWord r (padded w) (lo w)
def markerMap (r : Real M) := tableMap (markerTable r)

theorem dend (a : Num A i) (b : Num A j) :
    Num A (fun z => markerEnd (i z) (j z)) := dcrossing a (dstart a b)
theorem dsuffix (r : Real M) (a : Num A i) (b : Num A j) :
    Num A (fun z => suffix r (i z) (j z)) := filler_num r a (dend a b)
theorem dcell (r : Real M) {t : Γ → N M} (a : Num A i) (b : Num A j)
    (c : Num A k) (d : Num A t) :
    Num A (fun z => cell r (i z) (j z) (k z) (t z)) :=
  Num.cond (d.lt (dstart a b)) (Num.const _)
    (Num.cond (d.lt (dend a b)) c ((dsuffix r a b).look d))
theorem dword (r : Real M) (a : Num A i) (b : Num A j) (c : Num A k) :
    Num A (fun z => blockWord r (i z) (j z) (k z)) :=
  (dsuffix r a b).lo.tab (r:=fun z => cell r (i z) (j z) (k z))
    (dcell r a.up b.up c.up (Num.norm (V.last _)))
theorem wordStep (r x : Real M) :
    Step (fun i w => put w (blockWord r i (lo w) (bit x i))) :=
  fun a b => b.put (dword r a b.lo ((FnV.fixed (bitIn x)).call a))
theorem dbranch (r : Real M) {x : Γ → Real M} (a : RV A x) (b : Num A i) :
    Num A (fun z => branchWord r (x z) (i z)) := by
  have n := Num.norm (V.last A).up
  have w := Num.norm (V.last A.up)
  exact Num.iter (s:=fun z j t => put t (blockWord r j (lo t) (bit (x z) j)))
    (Num.const _) b (w.put (dword r n w.lo (a.up.up.bit.call n)))
theorem endsIn (r : Real M) : Inside (ends r) :=
  graph_exists (dbranch r (RV.const _) (Num.norm (V.root _))).lo
theorem markerIn (r : Real M) : Inside (markerTable r) :=
  graph_exists (dbranch r (dpadded (Num.norm (V.root _))) (Num.norm (V.root _)).lo)

theorem branch0 (r x : Real M) : branchWord r x 0 = 0 := iter_zero _ (wordStep r x)
theorem branchS (r x : Real M) (i : N M) :
    branchWord r x (S i) = put (branchWord r x i)
      (blockWord r i (lo (branchWord r x i)) (bit x i)) := iter_succ _ (wordStep r x) _
theorem markerChain (r x : Real M) : Chain (branchWord r x) := by
  refine ⟨graph_exists (dbranch r (RV.const _) (Num.norm (V.root _))),?_,?_⟩
  · intro i; rw [branchS]; exact grow _ _
  intro i; rw [branchS]; exact prePut _ _
theorem wordLength (r : Real M) (n d b : N M) :
    lo (blockWord r n d b) = lo (suffix r n d) := lo_tab _ _
theorem branchLength (r x : Real M) (n : N M) :
    lo (branchWord r x n) = ends r n := by
  unfold ends
  apply D.ind (r:=fun i => lo (branchWord r x i) = lo (branchWord r (blank M) i)) _ _ _ n
  · apply Num.eq <;> apply Num.lo <;> apply dbranch <;> fr
  · rw [branch0,branch0]
  intro i ih
  rw [branchS,branchS,size_put,size_put,stop,stop,wordLength,wordLength,ih]
theorem branchAgree (r x y : Real M) {n : N M} (e : Agree x y n) :
    branchWord r x n = branchWord r y n := by
  apply D.ind (r:=fun i => Agree x y i → branchWord r x i = branchWord r y i) _ _ _ n e
  · apply D.imp
    · apply dagree <;> fr
    apply Num.eq <;> apply dbranch <;> fr
  · intro _; rw [branch0,branch0]
  intro i ih h
  rw [branchS,branchS,ih (h.short (.inr (next _))),h i (next _)]

theorem treeEval (r x : Real M) (n : N M) :
    markerTable r (initial x n) = branchWord r x n := by
  have h : lo (initial x n) = n := lo_tab _ _
  rw [markerTable,h]
  exact branchAgree _ _ _ (sample x n).flip

theorem markerTree (r : Real M) : Tree (ends r) (markerTable r) := by
  refine ⟨endsIn r,markerIn r,?_,(markerChain r (blank M)).more,?_⟩
  · rw [ends,branch0,lo_zero]
  intro x n
  rw [treeEval]
  refine ⟨branchLength _ _ _,fun i hi => ?_⟩
  rw [table_bit (markerIn r),treeEval]
  exact congrArg bool ((markerChain r x).readout hi)

theorem suffixSize {r : Real M} (h : DenseTests r) (n d : N M) :
    d < lo (suffix r n d) ∧ markerEnd n d < lo (suffix r n d) := by
  have a := crossing_spec n d
  have b := (filler_spec h n (markerEnd n d)).1
  exact ⟨trans (llt a.1 a.2.1) b,b⟩

theorem endsS {r : Real M} (h : DenseTests r) (n : N M) :
    ends r (S n) = lo (suffix r n (ends r n)) := by
  change lo (branchWord r (blank M) (S n)) = _
  rw [branchS,size_put,stop,wordLength,branchLength,ite_eq_left (suffixSize h n _).1]

theorem cellBit (r x : Real M) {n i : N M} (a : ends r n ≤ i) (b : i < ends r (S n))
    (h : DenseTests r) :
    bit (markerMap r x) i = bool (cell r n (ends r n) (bit x n) i) := by
  have t := ((markerTree r).2.2.2.2 x (S n)).2
  rw [treeEval] at t
  have u : i < lo (branchWord r x (S n)) := by rwa [branchLength]
  have z := t i u
  rw [branchS] at z u
  rw [look_put u,branchLength,ite_eq_right (nlt a)] at z
  have v : Inside (cell r n (ends r n) (bit x n)) :=
    graph_exists (dcell r (Num.const _) (Num.const _) (Num.const _) (Num.norm (V.root _)))
  rw [endsS h] at b
  rwa [blockWord,look_tab v b] at z

theorem marker_meets {r : Real M} (h : DenseTests r) (x : Real M) :
    Gdelta r (markerMap r x) := by
  intro n
  let d := ends r n
  have a := crossing_spec n d
  apply (filler_spec h n (markerEnd n d)).2 (markerMap r x)
  intro i l t
  have il := ll (le_of_lt a.2.1) l
  have q : i < ends r (S n) := by rw [endsS h]; exact t
  rw [cellBit r x (ll a.1 il) q h,cell,ite_eq_right (nlt il),ite_eq_right (nlt l)]
  rfl
end IU823FO.CM642
