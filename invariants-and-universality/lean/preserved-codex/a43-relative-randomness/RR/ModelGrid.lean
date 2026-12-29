import RR.ModelTimed

/-! Internal finite averaging of conditional prices. The grid may refine
the common failure horizon by any internal number of bits. The starting
estimate counts pairs, the terminal estimate injects whole cylinders. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal.Consumer
universe u
variable {M : Model.{u}}
open Classical Computes Listing Joint
set_option maxHeartbeats 3000000
set_option maxRecDepth 4500
variable {Γ : Type u} {A : Ctx M Γ} {x : Γ → Real M} {i j h : Γ → N M}
variable {B R H : Real M} {p q : Op M} {n d k l a m : N M} {f : Fn M}

def cellAt (B R : Real M) (q p : Op M) (f : Fn M) (k n m i w : N M) :=
  let x := sample (f i)
  slice (Window (readings (pull q) B x) k n m (selected p R x)) n w

theorem cellD (B R : Real M) (q p : Op M) (g : Inside f) (k n : N M)
    (a : Num A h) (b : Num A i) (c : Num A j) :
    D A (fun z => cellAt B R q p f k n (h z) (i z) (j z)) := by
  apply D.exR
  let y := RV.view (V.last A)
  let v := (sampleD ((FnV.fixed g).call b)).up
  exact (c.up.eq (cylD y (Num.const n))).and
    ((agreeD (selectedD p R v) y a.up).and
      (stageD (runD (pull q) (dataD B v)) (Num.const _) (Num.const _) y))

theorem cell_def (B R : Real M) (q p : Op M) (g : Inside f) (k n m : N M) :
    SeqDef M (cellAt B R q p f k n m) :=
  fun b c => cellD B R q p g k n (Num.const _) b c

theorem cell_level (B R : Real M) (q p : Op M) (f : Fn M) (k n m : N M) :
    ∀ i w, cellAt B R q p f k n m i w → Level n w :=
  fun _ _ ⟨y,e,_⟩ => ⟨y,e⟩

def average (B R : Real M) (q p : Op M) (f : Fn M) (k n d m : N M) :=
  stretch (count (Pairs (cellAt B R q p f k n m) (pow d))) m

theorem average_in (B R : Real M) (q p : Op M) (g : Inside f) (k n d : N M) :
    Inside (average B R q p f k n d) := by
  let b := Num.norm (V.root M)
  apply graph_exists
  apply stretchD _ b
  apply countD (P:=fun z => Pairs (cellAt B R q p f k n (asN M z)) (pow d))
  let w := Num.norm (V.last (base M))
  apply D.exN
  apply D.exN
  let t := (Num.norm (V.last (base M).up)).up
  let s := Num.norm (V.last (base M).up.up)
  exact (w.up.up.eq (t.cp s)).and
    ((t.lt (Num.const _)).and (cellD B R q p g k n b.up.up.up t s))

theorem average_start (g : Inside f) (d n l : N M)
    (b : ∀ x, Budget (readings (pull q) B x)) (R : Real M) (p : Op M) :
    stretch (average B R q p f (ev l) n d l) l ≤ pow (plus d n) := by
  have u := pairs_paid (cell_def B R q p g (ev l) n l)
    (cell_level B R q p f (ev l) n l) (pow d) (ev l) (by
      intro i _
      have e := size_mono (windowR _ (ev l) n l (selected p R (sample (f i))))
        (stageR (readings (pull q) B (sample (f i))) (ev l) n) n (fun _ h => h.2)
      apply ll (stretch_mono _ e)
      apply ll (leP _ _)
      have t := b (sample (f i)) (ev l) n
      rw [stretch_s] at t
      exact t)
  rw [average,← stretch_assoc,show pow (plus d n) = stretch (pow d) n from stretch_assoc 1 d n]
  exact u

theorem terminal_rows (nd : n ≤ d) (g : Inside f) (h : Lists (Level d) (pow d) f)
    (c : Consistent p R) (v : ∀ x, stage H k n x → Timed B R q p k n x) :
    size (stage H k n) d ≤ count (Pairs (cellAt B R q p f k n n) (pow d)) := by
  let j := index f (pow d)
  let u := fun w => cp (j w) (Cyl (selected p R (sample w)) n)
  let t := Num.norm (V.root M)
  have e : Inside u := graph_exists (((FnV.fixed (index_in g _)).call t).cp
    (cylD (selectedD p R (sampleD t)) (Num.const n)))
  apply (size_card (stageR H k n) d).le
    (counted (SeqDef.row (pairsD (cell_def B R q p g k n n)) _)
      (pairs_bound (cell_level B R q p f k n n) _)) e
  · rintro _ ⟨x,rfl,hx⟩
    have a := h.recovers (x:=Cyl x d) ⟨x,rfl⟩
    refine ⟨_,_,rfl,a.1,?_⟩
    unfold cellAt
    rw [a.2]
    refine ⟨_,rfl,fun _ _ => rfl,timed_hit c (v _ ?_)⟩
    exact stageL H k n x _ ((agreeCyl (sample_mem _)).mono nd) hx
  rintro _ _ ⟨x,rfl,_⟩ ⟨y,rfl,_⟩ r
  have b := (cp_inj r).1
  exact (h.recovers (x:=Cyl x d) ⟨x,rfl⟩).2.symm.trans
    ((congrArg f b).trans (h.recovers (x:=Cyl y d) ⟨y,rfl⟩).2)

theorem average_end (g : Inside f) (h : Lists (Level (plus n a)) (pow (plus n a)) f)
    (c : Consistent p R) (v : ∀ x, stage H k n x → Timed B R q p k n x)
    (u : pow n < stretch (charge H k n) l) :
    pow (plus (plus n a) n) < stretch (average B R q p f k n (plus n a) n) l := by
  have b := terminal_rows (leP _ _) g h c v
  rw [size_scale (stageR _ _ _) (stageL _ _ _)] at b
  have y := stretch_lt n (stretch_lt a u)
  rw [stretch_swap (charge H k n) l,stretch_swap _ l n] at y
  rw [average,show pow (plus (plus n a) n) = stretch (stretch (pow n) a) n by
    unfold pow; rw [← stretch_assoc 1 n a,← stretch_assoc]]
  exact tll y (stretch_mono l (stretch_mono n b))

end RR.Internal.Consumer
