import ActionGraph1796

/-! Evaluate norms of affine words at named limits. The rational
coefficient used at stage n is determined by the scalar cut itself. -/
noncomputable section
namespace IU1796.Selector
open Filter Topology EastonBV EastonBV.Name IU1631 IU1632 IU1794 IU1794.Extension
open FixedCardinal FixedCardinal.SectionHost UniformSpace
universe u
variable {M : Hull.{u}} {G : Generic M C.{u}}

def lower (e : Cut.{u}) (n : ℕ) (q : ℚ) := testRat (fun _ => e) n q

theorem lower_read :
    ∀ᶠ M in club, ∀ G : Generic M C.{u}, ∀ e : Cut.{u}, ∀ x, At G e x →
      (∀ n q, G.holds (lower e n q) ↔ close x n q) := by
  have t (e : Cut.{u}) (n : ℕ) (q : ℚ) :=
    (Truth.atom (e q)).and (Truth.atom (e (q + width n))).neg
  unfold Truth at t
  filter_upwards [diagonalS fun e => countably fun n => countably (t e n)] with M r G e x p n q
  exact (r _ p.1 n q G).trans ((p.2 q).and ((not_congr (p.2 _)).trans not_lt))

theorem close_tends {x : ℝ} {r : ℕ → ℚ} (k : ∀ n, close x n (r n)) :
    Tendsto (fun n => (r n : ℝ)) atTop (𝓝 x) := by
  have l : Tendsto (fun n => x - (width n : ℝ)) atTop (𝓝 x) := by
    simpa only [width,Rat.cast_div,Rat.cast_add,Rat.cast_one,Rat.cast_natCast,sub_zero] using
      (tendsto_const_nhds (x := x)).sub
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' l tendsto_const_nhds
    (Eventually.of_forall fun n => ?_) (Eventually.of_forall fun n => (k n).1.le)
  have g := (k n).2
  rw [Rat.cast_add] at g
  exact sub_le_iff_le_add.mpr g

abbrev Word := ℚ → Label.{u} → Label.{u} → Label.{u} → Vec.{u}

def stage (a : Row.{u}) (w : Word.{u}) (e : Cut.{u}) (f g k : Seq.{u}) (n : ℕ) (q : ℚ) :=
  ⨆ i, ⨆ j, ⨆ l, ⨆ r : ℚ, (entry f n i ⊓ entry g n j ⊓ entry k n l ⊓ lower e n r) ⊓
    a (w r i j l) q

def readLimit (a : Row.{u}) (w : Word.{u}) (e : Cut.{u}) (f g k : Seq.{u}) : Cut.{u} :=
  fun q => ⨆ r : ℚ, Ground (q < r) C ⊓
    ⨆ N : ℕ, ⨅ n : ℕ, stage a w e f g k (n+N) r

def termsOf (G : Generic M C.{u}) (a : Row.{u}) (w : Word.{u})
    (x y z : Series M) (t : ℝ) (n : ℕ) (q : ℚ) :=
  ∃ r, close t n r ∧ G.holds (a (w r (x n).val (y n).val (z n).val) q)

theorem read_stage (w : Word.{u}) :
    ∀ᶠ M in club, ∀ G : Generic M C.{u}, ∀ a : Row.{u}, Has M a →
      ∀ e f g k t x y z, At G e t → Has M f → Has M g → Has M k →
      denotes G f x → denotes G g y → denotes G k z → ∀ n q,
      (G.holds (stage a w e f g k n q) ↔ termsOf G a w x y z t n q) := by
  have read (a : Row.{u}) (e : Cut.{u}) (f g k : Seq.{u}) (n : ℕ) (q : ℚ) :=
    Truth.someS fun i => Truth.someS fun j => Truth.someS fun l => someCount fun r : ℚ =>
      ((((Truth.atom (entry f n i)).and (Truth.atom (entry g n j))).and
        (Truth.atom (entry k n l))).and (Truth.atom (lower e n r))).and
        (Truth.atom (a (w r i j l) q))
  unfold Truth at read
  filter_upwards [lower_read.{u},diagonalS fun a => diagonalS fun e => diagonalS fun f =>
    diagonalS fun g => diagonalS fun k => countably fun n => countably (read a e f g k n)]
    with M l p G a ha e f g k t x y z he hf hg hk fx gy kz n q
  apply (p _ ha _ he.1 _ hf _ hg _ hk n q G).trans
  constructor
  · rintro ⟨i,hi,j,hj,d,hd,r,⟨⟨⟨u,v⟩,b⟩,c⟩,s⟩
    refine ⟨r,(l G _ _ he n r).mp c,?_⟩
    rw [(fx n ⟨i,hi⟩).mp u,(gy n ⟨j,hj⟩).mp v,(kz n ⟨d,hd⟩).mp b]
    exact s
  · rintro ⟨r,c,s⟩
    exact ⟨_,(x n).property,_,(y n).property,_,(z n).property,r,
      ⟨⟨⟨(fx n _).mpr rfl,(gy n _).mpr rfl⟩,(kz n _).mpr rfl⟩,(l G _ _ he n r).mpr c⟩,s⟩

theorem lim_test {a : Row.{u}} {w : Word.{u}} {x y z : Series M} {t b : ℝ}
    {s : ℕ → ℚ → ℝ}
    (read : ∀ n r, Tracks G (a (w r (x n).val (y n).val (z n).val)) (s n r))
    (lim : ∀ r : ℕ → ℚ, (∀ n, close t n (r n)) → Tendsto (fun n => s n (r n)) atTop (𝓝 b))
    (q : ℚ) :
    (∃ p : ℚ, q < p ∧ ∃ N, ∀ n, termsOf G a w x y z t (n+N) p) ↔ (q : ℝ) < b := by
  choose r hr _ using pick t
  constructor
  · rintro ⟨p,hp,N,h⟩
    choose u hu hv using h
    let v (n : ℕ) := if N ≤ n then u (n-N) else r n
    have e (n : ℕ) : v (n+N) = u n := by simp [v]
    have k (n : ℕ) : close t n (v n) := by
      by_cases g : N ≤ n
      · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le' g
        rw [e]
        exact hu i
      · simpa only [v,ite_eq_right g] using hr n
    refine (eventual_cut (lim v k) q).mp ⟨p,hp,N,fun n => ?_⟩
    rw [e]
    exact (read _ _ p).mp (hv n)
  · intro k
    obtain ⟨p,hp,N,h⟩ := (eventual_cut (lim r hr) q).mpr k
    exact ⟨p,hp,N,fun n => ⟨_,hr _,(read _ _ p).mpr (h n)⟩⟩

theorem read_limit (w : Word.{u}) :
    ∀ᶠ M in club, ∀ G : Generic M C.{u}, ∀ a : Row.{u}, Has M a →
      ∀ e f g k t x y z, At G e t → Has M f → Has M g → Has M k →
      denotes G f x → denotes G g y → denotes G k z → ∀ (s : ℕ → ℚ → ℝ) b,
      (∀ n r, Tracks G (a (w r (x n).val (y n).val (z n).val)) (s n r)) →
      (∀ r : ℕ → ℚ, (∀ n, close t n (r n)) → Tendsto (fun n => s n (r n)) atTop (𝓝 b)) →
      At G (readLimit a w e f g k) b := by
  have t (a : Row.{u}) (e : Cut.{u}) (f g k : Seq.{u}) (q : ℚ) :=
    someCount fun r : ℚ => (truth_ground (q < r)).and
      (someCount fun N : ℕ => allCount fun n : ℕ => Truth.atom (stage a w e f g k (n+N) r))
  unfold Truth at t
  filter_upwards [read_stage w,diagonalS fun a => diagonalS fun e => diagonalS fun f =>
    diagonalS fun g => diagonalS fun k =>
      (has (readLimit a w e f g k)).and (countably (t a e f g k))]
    with M j p G a ha e f g k b x y z he hf hg hk fx gy kz s c read lim
  obtain ⟨o,h⟩ := p _ ha _ he.1 _ hf _ hg _ hk
  refine ⟨o,fun q => (h q G).trans ?_⟩
  simp only [j G a ha e f g k b x y z he hf hg hk fx gy kz]
  exact lim_test read lim q

end IU1796.Selector
