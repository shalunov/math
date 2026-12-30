import FirstJump.Scalar.Internal.Grid
import RR.ModelCover

/-! The model's two binary expansions are both retained by the closed relation. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace FirstJump.Scalar.Internal
universe u
variable {M : Model.{u}}
open Classical RR.Internal.Rounding RR.Internal.Energy RR.Internal.Cubical
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000
variable {Γ : Type u} {A : Ctx M Γ} {i j k l : Γ → N M}
variable {a b c d e f g h m n p q r s t x y z u₀ v₀ : N M}
variable {X Y Z R T W V U : Real M}


/-- Intersection test of the source image interval with the target interval. -/
def Box (d s t b y : N M) :=
  numerator d s t b ≤ S y ⊠ scale d ∧ y ⊠ scale d ≤ numerator d (S s) (S t) (S b)

def Cell (R T X Y : Real M) (n : N M) :=
  Box (pow n) (rank R n) (rank T n) (rank X n) (rank Y n)

def Graph (R T X Y : Real M) := ∀ n, Cell R T X Y n

theorem scaleD (a : Num A i) : Num A (fun z => scale (i z)) := by
  have c₀ := timesD (timesD a a) a
  have q₀ := c₀.add c₀
  exact (q₀.add q₀).add (q₀.add q₀)

theorem boxD {t : Γ → N M} (v : Num A i) (w : Num A j) (a : Num A k) (b : Num A l)
    (y : Num A t) : D A (fun z => Box (i z) (j z) (k z) (l z) (t z)) :=
  ((numeratorD v w a b).le (timesD y.s (scaleD v))).and
    ((timesD y (scaleD v)).le (numeratorD v w.s a.s b.s))

theorem cellD {r t x y : Γ → Real M} (a : RV A r) (b : RV A t) (c : RV A x)
    (d : RV A y) (p : Num A i) :
    D A (fun z => Cell (r z) (t z) (x z) (y z) (i z)) :=
  boxD (stretchD (Num.const _) p) (rankD a p) (rankD b p) (rankD c p) (rankD d p)

theorem graphD {r t x y : Γ → Real M} (a : RV A r) (b : RV A t) (c : RV A x)
    (d : RV A y) : D A (fun z => Graph (r z) (t z) (x z) (y z)) :=
  D.allN (cellD a.up b.up c.up d.up (Num.norm (V.last _)))

theorem rank_lower (X : Real M) (n m : N M) :
    stretch (rank X n) m ≤ rank X (n ⊞ m) := by
  apply D.ind (r:=fun i => stretch (rank X n) i ≤ rank X (n ⊞ i)) _ _ _ m
  · let v := Num.norm (V.root M)
    exact (stretchD (Num.const _) v).le (rankD (RV.const _) ((Num.const _).add v))
  · rw [stretch_zero,p0];exact refl _
  intro i h
  rw [stretch_s,ps]
  exact ll (sum_mono h h) (rank_interval X _).1

theorem rank_refines (X : Real M) (n m : N M) :
    rank X n ⊠ pow m ≤ rank X (n ⊞ m) ∧ S (rank X (n ⊞ m)) ≤ S (rank X n) ⊠ pow m := by
  rw [times_comm,times_pow,times_comm,times_pow]
  exact ⟨rank_lower _ _ _,Sle.mpr (rank_grow _ (next _) _)⟩

theorem pow_add (n m : N M) : pow (n ⊞ m) = pow n ⊠ pow m := by
  rw [times_comm,times_pow,pow,stretch_assoc];rfl

theorem scaled_homogeneous (d m r : N M) :
    (m ⊠ r) ⊠ scale (d ⊠ r) = (m ⊠ scale d) ⊠ (r ⊠ r ⊠ r ⊠ r) := by
  rw [scale_scale];ac_rfl

theorem cell_mono (v : n ≤ m) (h : Cell R T X Y m) : Cell R T X Y n := by
  obtain ⟨k,rfl⟩ := apart v
  let D₀ := pow (n ⊞ k)
  have a (Z : Real M) := rank_refines Z n k
  have b (Z : Real M) : S (rank Z n) ⊠ pow k ≤ D₀ := by
    unfold D₀
    rw [pow_add]
    exact times_mono (Sle.mpr (rank_bound _ _)) _
  have c (Z : Real M) : rank Z n ⊠ pow k ≤ D₀ :=
    ll (a _).1 (.inr (rank_bound _ _))
  have w := pow_pos k
  have p := positive_times (positive_times (positive_times w w) w) w
  have u := ordered (a X).1 (.inr (rank_bound _ _)) (c R) (c T) (a R).1 (a T).1
  have l := ordered (a X).2 (b X) (Sle.mpr (rank_bound _ _))
    (Sle.mpr (rank_bound _ _)) (a R).2 (a T).2
  have e := ll u (ll h.1 (times_mono (a Y).2 _))
  have f := ll (times_mono (a Y).1 _) (ll h.2 l)
  unfold D₀ at e f
  rw [pow_add,homogeneous (.inr (rank_bound _ _)),scaled_homogeneous] at e
  rw [pow_add,homogeneous (Sle.mpr (rank_bound _ _)),scaled_homogeneous] at f
  exact ⟨strip_mul p e,strip_mul p f⟩

theorem rank_onto (v : x < pow n) : ∃ X : Real M, rank X n = x := by
  obtain ⟨w,_,h⟩ := number_onto v
  exact ⟨sample w,h⟩

/-- Choose the right-hand inverse cell at the target's lower endpoint. -/
def cross (d s t y : N M) :=
  minim (fun i => y < numerator d s t (S i))

theorem crossD (v : Num A i) (w : Num A j) (a : Num A k) (b : Num A l) :
    Num A (fun z => cross (i z) (j z) (k z) (l z)) :=
  minD (P:=fun z i₀ => l z < numerator (i z) (j z) (k z) (S i₀))
    (b.up.lt
      (numeratorD v.up w.up a.up (Num.norm (V.last _)).s))

theorem crossing (p : 0 < d) (v : y < d ⊠ scale d) (s t : N M) :
    cross d s t y < d ∧ numerator d s t (cross d s t y) ≤ y ∧
      y < numerator d s t (S (cross d s t y)) := by
  obtain ⟨w,hw⟩ := (casesN d).resolve_left (Ne.symm (ne_of_lt p))
  let P := fun i => y < numerator d s t (S i)
  have h : P w := by
    unfold P
    rw [← hw,at_end]
    exact v
  have r : LocalPred M P := fun t => (Num.const _).lt
    (numeratorD (Num.const _) (Num.const _) (Num.const _) t.s)
  have a : Machine.Smallest P (cross d s t y) := min_spec r ⟨w,h⟩
  have j : cross d s t y ≤ w := (total _ _).resolve_right (fun e => a.2 _ e h)
  refine ⟨tll (ltS.mpr j) (.inl hw.symm),?_,a.1⟩
  rcases casesN (cross d s t y) with h₀|⟨i,h₀⟩
  · rw [h₀,at_zero];exact zle _
  rw [h₀]
  exact (total _ _).resolve_right (a.2 i (by rw [h₀];exact next _))

theorem preimage_cell (R T Y : Real M) (n : N M) : ∃ X, Cell R T X Y n := by
  have c := crossing (pow_pos n) (strict_times (rank_bound Y n) (scale_pos (pow_pos n))) (rank R n) (rank T n)
  obtain ⟨X,h⟩ := rank_onto c.1
  refine ⟨X,?_⟩
  unfold Cell
  rw [h]
  exact ⟨ll c.2.1 (times_mono (.inr (next _)) _),
    ll (.inr c.2.2) (ordered (refl _) (Sle.mpr c.1) (.inr (rank_bound _ _))
      (.inr (rank_bound _ _)) (.inr (next _)) (.inr (next _)))⟩

theorem image_cell (R T X : Real M) (n : N M) : ∃ Y, Cell R T X Y n := by
  let d := pow n
  let u := numerator d (rank R n) (rank T n) (rank X n)
  let P := fun i => u ≤ S i ⊠ scale d
  obtain ⟨w,hw⟩ := (casesN d).resolve_left (Ne.symm (ne_of_lt (pow_pos n)))
  have e : P w := by
    unfold P
    rw [← hw]
    exact max_image (.inr (rank_bound _ _)) (.inr (rank_bound _ _)) (.inr (rank_bound _ _))
  have f : LocalPred M P := fun t => (Num.const _).le (timesD t.s (Num.const _))
  have g := min_spec f ⟨w,e⟩
  have l : minim P ≤ w := (total _ _).resolve_right (fun z => g.2 _ z e)
  obtain ⟨Y,y⟩ := rank_onto (n:=n) (tll (ltS.mpr l) (.inl hw.symm))
  refine ⟨Y,?_⟩
  unfold Cell
  rw [y]
  have b : minim P ⊠ scale d ≤ u := by
    rcases casesN (minim P) with h₀|⟨i,h₀⟩
    · rw [h₀,zeroL];exact zle _
    rw [h₀]
    exact .inr ((split_lt _ _).resolve_right (g.2 i (by rw [h₀];exact next _)))
  exact ⟨g.1,ll b (ordered (.inr (next _)) (Sle.mpr (rank_bound _ _)) (.inr (rank_bound _ _))
    (.inr (rank_bound _ _)) (.inr (next _)) (.inr (next _)))⟩

theorem compact {P : N M → Real M → Prop} (d : ChoiceDef M P) (l : ∀ n, Local n (P n))
    (u : ∀ m n, m ≤ n → ∀ X, P n X → P m X) (e : ∀ n, ∃ X, P n X) :
    ∃ X, ∀ n, P n X := by
  apply Classical.byContradiction
  intro a
  obtain ⟨n,r⟩ := RR.Internal.bounded_stage (P:=fun n X => ¬ P n X)
    (fun i x => (d i x).neg) (fun i => (l i).neg)
    (fun i j h X q v => q (u i j h X v)) (fun X => Classical.not_forall.mp fun h => a ⟨X,h⟩)
  obtain ⟨X,h⟩ := e n
  exact r X h

theorem onto (R T Y : Real M) : ∃ X, Graph R T X Y :=
  compact (P:=fun n X => Cell R T X Y n)
    (fun i x => cellD (RV.const _) (RV.const _) x (RV.const _) i)
    (fun _ _ _ a v => by simp only [Cell] at *; rwa [← rank_agree a])
    (fun _ _ h _ => cell_mono h) (preimage_cell R T Y)

theorem total_image (R T X : Real M) : ∃ Y, Graph R T X Y :=
  compact (P:=fun n Y => Cell R T X Y n)
    (fun i y => cellD (RV.const _) (RV.const _) (RV.const _) y i)
    (fun _ _ _ a v => by simp only [Cell] at *; rwa [← rank_agree a])
    (fun _ _ h _ => cell_mono h) (image_cell R T X)

end FirstJump.Scalar.Internal
