import IU8101ADPrefix

/-! The extra metric data are strict upper cuts at all nonnegative dyadic
rationals. The old dyadic balls and the point code stay unchanged. -/
open IU16410 IU823FO
noncomputable section
namespace IU8101.FO
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 1500000
set_option maxRecDepth 4100

/-- Comparison with a / 2^n. -/
def Below (M : Model.{u}) (R : M.obj) (n a : N M) (x y : M.obj) :=
  M.atPair R (M.ordered n.v a.v) (M.ordered x y)

def scale (a g : N M) := iter a (fun _ t => ev t) g

theorem scaleN {a g : Γ → N M} (ha : Num A a) (hg : Num A g) :
    Num A (fun v => scale (a v) (g v)) := by
  apply Num.iter (s:=fun _ _ t => ev t) ha hg
  unfold ev
  fd

theorem stepEv : Step (M:=M) (fun _ t => ev t) := fun _ n => n.add n

theorem scale0 (a : N M) : scale a 0 = a := iter_zero _ stepEv
theorem scaleS (a g : N M) : scale a (S g) = ev (scale a g) := iter_succ _ stepEv _

def Cauchy (M : Model.{u}) (d : M.obj) (f : N M → M.obj) :=
  ∀ n : N M, ∃ k : N M, ∀ i j : N M, k ≤ i → k ≤ j → Close M d n (f i) (f j)

def Tends (M : Model.{u}) (d : M.obj) (f : N M → M.obj) (x : M.obj) :=
  ∀ n : N M, ∃ k : N M, ∀ i : N M, k ≤ i → Close M d n x (f i)

/-- The usual rounded upper cuts for nonnegative finite distances.
Splitting a dyadic unit does not change the distance bound. Rounding
says that a strict bound admits a smaller dyadic upper bound. -/
structure Metric (M : Model.{u}) (Y d R : M.obj) : Prop where
  balls : ∀ n x y, M.mem x Y → M.mem y Y → (Close M d n x y ↔ Below M R n 1 x y)
  finite : ∀ x y, M.mem x Y → M.mem y Y → ∃ a, Below M R 0 a x y
  zero : ∀ n x y, M.mem x Y → M.mem y Y → ¬ Below M R n 0 x y
  diag : ∀ n x, M.mem x Y → Below M R n 1 x x
  sym : ∀ n a x y, M.mem x Y → M.mem y Y → Below M R n a x y → Below M R n a y x
  mono : ∀ n a b x y, M.mem x Y → M.mem y Y → a ≤ b →
    Below M R n a x y → Below M R n b x y
  refineCut : ∀ n a x y, M.mem x Y → M.mem y Y →
    (Below M R n a x y ↔ Below M R (S n) (ev a) x y)
  rounded : ∀ n a x y, M.mem x Y → M.mem y Y → Below M R n a x y →
    ∃ g b : N M, S b = scale a g ∧ Below M R (plus n g) b x y
  triangle : ∀ n a b x z y, M.mem x Y → M.mem z Y → M.mem y Y →
    Below M R n a x z → Below M R n b z y → Below M R n (plus a b) x y

/-- The old presentation supplies density and separation. Completeness
only quantifies over the model's own sequences. -/
structure Polish (M : Model.{u}) (Y d c R : M.obj) : Prop where
  dense : DenseMetric M Y d c
  dist : Metric M Y d R
  complete : ∀ s, On M M.omega s → (∀ i : N M, M.mem (read M s i.v) Y) →
    Cauchy M d (fun i => read M s i.v) →
    ∃ x, M.mem x Y ∧ Tends M d (fun i => read M s i.v) x

variable {Y d R x y : M.obj}

theorem Metric.refined (a : Metric M Y d R) (hx : M.mem x Y) (hy : M.mem y Y)
    (n b g : N M) :
    Below M R n b x y ↔ Below M R (plus n g) (scale b g) x y := by
  apply D.ind (r:=fun i => Below M R n b x y ↔ Below M R (plus n i) (scale b i) x y) _ _ _ g
  · unfold Below Sets.atPair
    repeat' first | with_reducible apply scaleN | fo2
  · rw [p0,scale0]
  · intro i ih
    rw [ps,scaleS,← a.refineCut _ _ _ _ hx hy]
    exact ih

theorem Metric.antitone (a : Metric M Y d R) (hx : M.mem x Y) (hy : M.mem y Y)
    {n i : N M} (le : n ≤ i) (c : Close M d i x y) : Close M d n x y := by
  apply D.ind (r:=fun j => n ≤ j → Close M d j x y → Close M d n x y) _ _ _ i le c
  · unfold Close Sets.atPair
    fd
  · intro h
    rw [anti h (zle _)]
    exact id
  intro j ih h v
  rcases h with rfl|h
  · exact v
  apply ih (ltS.mp h)
  rw [a.balls j _ _ hx hy,a.refineCut _ _ _ _ hx hy]
  exact a.mono _ _ _ _ _ hx hy (leP 1 1) ((a.balls _ _ _ hx hy).mp v)

theorem Metric.flip (a : Metric M Y d R) (hx : M.mem x Y) (hy : M.mem y Y)
    {n : N M} (c : Close M d n x y) : Close M d n y x :=
  (a.balls _ _ _ hy hx).mpr (a.sym _ _ _ _ hx hy ((a.balls _ _ _ hx hy).mp c))

/-- A positive rational margin to radius 2^(-n), of size 2^(-n-g).
The same margin must work eventually. -/
def Margin (M : Model.{u}) (R : M.obj) (n : N M) (f : N M → M.obj) (y : M.obj) :=
  ∃ g b k : N M, S b = scale 1 g ∧
    ∀ i : N M, k ≤ i → Below M R (plus n g) b (f i) y

theorem Metric.margin_iff (a : Metric M Y d R) {f : N M → M.obj}
    (hf : ∀ i, M.mem (f i) Y) (hx : M.mem x Y) (hy : M.mem y Y)
    (lim : Tends M d f x) (n : N M) :
    Close M d n x y ↔ Margin M R n f y := by
  rw [a.balls n _ _ hx hy]
  constructor
  · intro h
    obtain ⟨g,b,eq,hb⟩ := a.rounded _ _ _ _ hx hy h
    obtain ⟨k,hk⟩ := lim (plus n (S g))
    refine ⟨S g,S (ev b),k,?_,fun i hi => ?_⟩
    · rw [scaleS,← eq,evS]
    have c := a.flip hx (hf i) (hk i hi)
    rw [a.balls _ _ _ (hf i) hx,ps] at c
    have e := a.triangle _ _ _ _ _ _ (hf i) hx hy c ((a.refineCut _ _ _ _ hx hy).mp hb)
    rw [ps]
    change Below M R _ (plus (S 0) (ev b)) _ _ at e
    rwa [sp,zp] at e
  · rintro ⟨g,b,k,eq,h⟩
    obtain ⟨l,hl⟩ := lim (plus n g)
    let i := plus k l
    have c := (a.balls _ _ _ hx (hf i)).mp (hl i (leQ _ _))
    have e := a.triangle _ _ _ _ _ _ hx (hf i) hy c (h i (leP _ _))
    rw [a.refined hx hy n 1 g,← eq]
    change Below M R _ (plus (S 0) b) _ _ at e
    rwa [sp,zp] at e

end IU8101.FO
