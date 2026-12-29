import RR.ModelRoundedLaw

/-! Finite test grids with a fixed fallback tape T. The terminal
cylinder only needs the certified prefix. No full-domain assumption on
the positive selector is needed, even on grids consisting of ties. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal.Rounding
universe u
variable {M : Model.{u}}
open Classical Computes Listing Consumer Joint
set_option maxHeartbeats 3000000
set_option maxRecDepth 4500
variable {Γ : Type u} {A : Ctx M Γ} {i j h : Γ → N M}
variable {B R H T : Real M} {p q : Op M} {n d k l a m : N M} {f : Fn M}

def cell (B R T : Real M) (q p : Op M) (f : Fn M) (k n m i w : N M) :=
  let x := sample (f i)
  slice (Window (readings (pull q) B x) k n m (clean p R T x)) n w

theorem cellD (B R T : Real M) (q p : Op M) (g : Inside f) (k n : N M)
    (a : Num A h) (b : Num A i) (c : Num A j) :
    D A (fun z => cell B R T q p f k n (h z) (i z) (j z)) := by
  apply D.exR
  let y := RV.view (V.last A)
  let v := (sampleD ((FnV.fixed g).call b)).up
  exact (c.up.eq (cylD y (Num.const n))).and
    ((agreeD (cleanD p R T v) y a.up).and
      (stageD (runD (pull q) (dataD B v)) (Num.const _) (Num.const _) y))

theorem cell_def (B R T : Real M) (q p : Op M) (g : Inside f) (k n m : N M) :
    SeqDef M (cell B R T q p f k n m) :=
  fun b c => cellD B R T q p g k n (Num.const _) b c

theorem cell_level (B R T : Real M) (q p : Op M) (f : Fn M) (k n m : N M) :
    ∀ i w, cell B R T q p f k n m i w → Level n w :=
  fun _ _ ⟨y,e,_⟩ => ⟨y,e⟩

def mean (B R T : Real M) (q p : Op M) (f : Fn M) (k n d m : N M) :=
  stretch (count (Pairs (cell B R T q p f k n m) (pow d))) m

theorem mean_in (B R T : Real M) (q p : Op M) (g : Inside f) (k n d : N M) :
    Inside (mean B R T q p f k n d) := by
  let b := Num.norm (V.root M)
  apply graph_exists
  apply stretchD _ b
  apply countD (P:=fun z => Pairs (cell B R T q p f k n (asN M z)) (pow d))
  let w := Num.norm (V.last (base M))
  apply D.exN
  apply D.exN
  let t := (Num.norm (V.last (base M).up)).up
  let s := Num.norm (V.last (base M).up.up)
  exact (w.up.up.eq (t.cp s)).and
    ((t.lt (Num.const _)).and (cellD B R T q p g k n b.up.up.up t s))

theorem mean_start (g : Inside f) (d n l : N M)
    (b : ∀ x, Budget (readings (pull q) B x)) (R T : Real M) (p : Op M) :
    stretch (mean B R T q p f (ev l) n d l) l ≤ pow (plus d n) := by
  have u := pairs_paid (cell_def B R T q p g (ev l) n l)
    (cell_level B R T q p f (ev l) n l) (pow d) (ev l) (by
      intro i _
      have e := size_mono (windowR _ (ev l) n l (clean p R T (sample (f i))))
        (stageR (readings (pull q) B (sample (f i))) (ev l) n) n (fun _ h => h.2)
      apply ll (stretch_mono _ e)
      apply ll (leP _ _)
      have t := b (sample (f i)) (ev l) n
      rw [stretch_s] at t
      exact t)
  rw [mean,← stretch_assoc,show pow (plus d n) = stretch (pow d) n from stretch_assoc 1 d n]
  exact u

theorem terminal_extensions (nd : n ≤ d) (h : Inside f) (e : Lists (Level d) (pow d) f)
    (c : Consistent p R) (z : ∀ x, stage H k n x → Timed B R q p k n x) (m : N M) :
    stretch (size (stage H k n) d) m ≤
      count (Pairs (cell B R T q p f k (plus n m) n) (pow d)) := by
  let j := index f (pow d)
  let out := fun w => clean p R T (sample w)
  let t := fun w => cp (j (lo w)) (Cyl (paste (out (lo w)) (sample (hi w)) n) (plus n m))
  let i := Num.norm (V.root M)
  have a : Inside t := graph_exists (((FnV.fixed (index_in h _)).call i.lo).cp
    (cylD (pasteD (cleanD p R T (sampleD i.lo)) (sampleD i.hi) n) (Num.const _)))
  have b : SeqDef M (cell B R T q p f k (plus n m) n) := cell_def B R T q p h k (plus n m) n
  apply (copy_count (slice_local (stageR H k n) d) (size_card (stageR H k n) d) m).le
    (counted (SeqDef.row (pairsD b) _)
      (pairs_bound (cell_level B R T q p f k (plus n m) n) _)) a
  · rintro _ ⟨_,w,rfl,⟨r,rfl,hx⟩,_⟩
    have y := e.recovers (x:=Cyl r d) ⟨r,rfl⟩
    simp only [t,lo_cp,hi_cp,j]
    refine ⟨_,_,rfl,y.1,?_⟩
    unfold cell
    rw [y.2]
    have l := paste_prefix (out (Cyl r d)) (sample w) n
    refine ⟨_,rfl,l,stage_mono (leP _ _) _ (stageL _ _ _ _ _ l (clean_timed c (z _ ?_) T))⟩
    exact stageL H k n r _ ((agreeCyl (sample_mem _)).mono nd) hx
  rintro _ _ ⟨_,w,rfl,⟨r,rfl,_⟩,iw⟩ ⟨_,y,rfl,⟨s,rfl,_⟩,iy⟩ l
  simp only [t,lo_cp,hi_cp] at l
  obtain ⟨u,v⟩ := cp_inj l
  have q : Cyl r d = Cyl s d := (e.recovers (x:=Cyl r d) ⟨r,rfl⟩).2.symm.trans
    ((congrArg f u).trans (e.recovers (x:=Cyl s d) ⟨s,rfl⟩).2)
  rw [q] at v ⊢
  rw [paste_inj _ iw iy v]

def Persistent (B R T : Real M) (q p : Op M) (l n : N M) :=
  ∀ m a f, Inside f → Lists (Level (plus n a)) (pow (plus n a)) f →
    Expensive (mean B R T q p f (ev l) (plus n m) (plus n a))
      (pow (plus (plus n a) (plus n m))) l n

theorem persist_clean (b : ∀ x, Budget (readings (pull q) B x))
    (c : Consistent p R) (y : S k ≤ n)
    (v : ∀ x, stage H (ev (S k)) n x → Timed B R q p (ev (S k)) n x)
    (z : pow n < stretch (charge H (ev (S k)) n) k) :
    Persistent B R T q p (S k) n := by
  intro m a f h e
  have t := terminal_extensions (T:=T) (leP _ _) h e c v m
  rw [size_scale (stageR _ _ _) (stageL _ _ _)] at t
  apply excess (mean_in B R T q p h _ _ _) y (mean_start h _ _ _ b R T p)
  have w := stretch_lt n (stretch_lt m (stretch_lt a z))
  rw [stretch_swap (charge H _ _) k,stretch_swap _ k m,stretch_swap _ k n] at w
  have r : pow (plus (plus n a) (plus n m)) = stretch (stretch (stretch (pow n) a) m) n := by
    unfold pow
    rw [stretch_assoc 1 (plus n a),stretch_assoc 1 n a,stretch_assoc _ n m,stretch_swap _ n m]
  rw [mean,r]
  exact tll w (stretch_mono k (stretch_mono n t))

end RR.Internal.Rounding
