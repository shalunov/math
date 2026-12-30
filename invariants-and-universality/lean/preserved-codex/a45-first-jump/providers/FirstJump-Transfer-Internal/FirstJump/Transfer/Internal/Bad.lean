import FirstJump.Transfer.Internal.Clock

/-! The comparison test. At level j take k = S j. The window for a step
is [d_s,x_{s+1}) on the dyadic grid. The half-open convention includes
exactly the cylinders whose indices run from d_s up to x_{s+1}. -/
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal.Cubical
noncomputable section
namespace FirstJump.Transfer.Internal
universe u
variable {M : Model.{u}}
open Classical Computes
set_option maxHeartbeats 4100000
set_option maxRecDepth 5500
variable {a b f : Fn M} {y r z V : Real M} {i j k m n : N M} {P Q : Real M → Prop}

def badWin (a b : Fn M) (k i : N M) :=
  window (S (plus i k)) (anchor a b k i) (inc a i)
def spent (a b : Fn M) (k n : N M) (x : Real M) :=
  ∃ i, i < n ∧ badWin a b k i x

theorem badD (u : Computes f a) (v : Computes f b) (k : N M) :
    ChoiceDef M (badWin a b k) :=
  windowD (Computes.succ (o:=f) (ident.add (kon k))).1 (anchorPC u v (kon k) ident).1
    (incPC u ident).1

theorem badL (a b : Fn M) (k i : N M) : Local (S (plus i k)) (badWin a b k i) :=
  windowL _ _ _

theorem bad_stream (u : Computes (bit y) a) (v : Computes (bit y) b) :
    ∃ V, Stream y V ∧ ∀ j x, OpenAt V j x ↔ ∃ i, badWin a b (S j) i x := by
  let d := fun i : N M => S (plus (hi i) (S (lo i)))
  let A := fun i : N M => badWin a b (S (lo i)) (hi i)
  have t : Computes (bit y) d := (ident.right.add ident.left.succ).succ
  have q : Check (bit y) (fun z => A (lo z) (sample (hi z))) :=
    windowPC t (anchorPC u v ident.left.succ ident.right) (incPC u ident.right)
  obtain ⟨V,l,h⟩ := emit_decidable t (A:=A) (fun i => badL _ _ _ _) q
    (P:=fun j i => lo i = j) (Check.eq ident.right.left ident.left)
  refine ⟨V,l,fun j x => ?_⟩
  rw [h]
  constructor
  · rintro ⟨i,rfl,z⟩
    exact ⟨hi i,z⟩
  rintro ⟨i,z⟩
  exact ⟨cp j i,lo_cp _ _,by simpa only [A,lo_cp,hi_cp]⟩

theorem spentD (u : Computes f a) (v : Computes f b) (k : N M) :
    ChoiceDef M (spent a b k) := by
  intro Γ C i x n r
  apply D.exN
  let t := Num.norm (V.last C)
  exact (t.lt n.up).and (badD u v k t r.up)

theorem spentR (u : Computes f a) (v : Computes f b) (k n : N M) :
    Region M (spent a b k n) := fun r => spentD u v k (Num.const _) r

theorem spentL (a b : Fn M) (k n : N M) : Local (plus n k) (spent a b k n) := by
  rintro x y h ⟨i,l,t⟩
  have s := monoL k (Sle.mpr l)
  rw [sp] at s
  exact ⟨i,l,(badL a b k i).upward s _ _ h t⟩

theorem spent_cost (u : Computes f a) (v : Computes f b) (h : Name z a) (k n : N M) :
    size (spent a b k n) (plus n k) ≤ a n := by
  apply D.ind (r:=fun i => size (spent a b k i) (plus i k) ≤ a i) _ _ _ n
  · let i := Num.norm (V.root M)
    let d := i.add (Num.const k)
    apply Num.le _ ((FnV.fixed u.1).call i)
    apply countD (P:=fun z => slice (spent a b k (asN M z)) (plus (asN M z) k))
    apply D.exR
    let x := RV.view (V.last (base M).up)
    exact ((Num.norm (V.last (base M))).up.eq (cylD x d.up.up)).and (spentD u v k i.up.up x)
  · rw [size,(Card.zero (P:=slice (spent a b k 0) (plus 0 k))
      (fun _ ⟨_,_,i,l,_⟩ => lt0 i l)).value]
    exact zle _
  intro i ih
  rw [sp]
  have t : ∀ x, spent a b k (S i) x → spent a b k i x ∨ badWin a b k i x := by
    rintro x ⟨j,d,z⟩
    rcases ltS.mp d with rfl|p
    · exact .inr z
    exact .inl ⟨j,p,z⟩
  apply ll (size_split (spentR u v k (S i)) (spentR u v k i) (windowR _ _ _) t _)
  rw [size_succ (spentR u v k i) (spentL a b k i)]
  apply ll (sum_mono (sum_mono ih ih) (window_size_le _ _ _))
  exact .inl (cut_eq (h.rise i))

theorem clopen_cost (p : Region M P) (u : Local m P) (q : Region M Q) (v : Local n Q)
    (sub : ∀ x, P x → Q x) (c : stretch (size Q n) k ≤ pow n) :
    stretch (size P m) k ≤ pow m := by
  have t := size_mono p q (plus m n) sub
  rw [size_scale p u,comm m n,size_scale q v] at t
  apply cancel_stretch (n:=n)
  rw [stretch_swap]
  apply ll (stretch_mono k t)
  rw [stretch_swap]
  apply ll (stretch_mono m c)
  exact .inl (scaled_pow _ _)

theorem bad_budget (u : Computes f a) (v : Computes f b) (h : Name z a)
    (e : ∀ j x, OpenAt V j x ↔ ∃ i, badWin a b (S j) i x) : Budget V := by
  intro j m
  let k := S j
  have l : Inside (fun i => S (plus i k)) := (Computes.succ (o:=f) (ident.add (kon k))).1
  obtain ⟨n,t⟩ := limit_family (badD u v k) l (badL a b k) (P:=fun _ => True)
    (fun _ => (D.no _).neg.congr fun _ => by simp) (stageR V j m) (stageL V j m)
    (fun x d => let ⟨i,s⟩ := (e j x).mp (stage_open _ d); ⟨i,trivial,s⟩)
  apply clopen_cost (stageR V j m) (stageL V j m) (spentR u v k n) (spentL a b k n)
    (fun x d => let ⟨i,g,_,z⟩ := t x d; ⟨i,g,z⟩)
  apply ll (stretch_mono _ (spent_cost u v h _ _))
  apply ll (stretch_mono _ (ll (h.low n) (le_of_lt (rank_bound z n))))
  exact .inl (stretch_assoc _ _ _).symm

/-- A level missed by the source forces the comparison clock to stay
within the source's lower binary prefixes. -/
theorem missed (u : Computes f a) (v : Computes f b) (h : Name r b)
    (e : ∀ i, ¬badWin a b k i r) (n : N M) :
    clock a b k n ≤ rank r (plus n k) := by
  apply D.ind (r:=fun i => clock a b k i ≤ rank r (plus i k)) _ _ _ n
  · let i := Num.norm (V.root M)
    exact ((FnV.fixed (clockIn u v k)).call i).le (rankD (RV.const _) (i.add (Num.const _)))
  · rw [clock0 u.1 v.1]; exact zle _
  intro i ih
  rw [clockS u.1 v.1,sp]
  apply (total _ _).resolve_right
  intro c
  apply e i
  refine ⟨?_,c⟩
  exact ll (double_le (later_le ih ((rankLe _ _ _ _).mpr (h.low i)))) (rank_interval _ _).1

theorem comparison (u : Computes (bit y) a) (v : Computes (bit y) b)
    (ha : Name z a) (hb : Name r b) (hr : MartinLof y r) :
    ∃ k : N M, 0 < k ∧ ∀ n, clock a b k n ≤ rank r (plus n k) := by
  obtain ⟨V,⟨f,c,d⟩,l⟩ := bad_stream u v
  obtain ⟨j,t⟩ := hr f V c d (bad_budget u v ha l)
  exact ⟨S j,ltS.mpr (zle _),missed u v hb (fun i h => t ((l _ _).mpr ⟨i,h⟩))⟩

end FirstJump.Transfer.Internal
