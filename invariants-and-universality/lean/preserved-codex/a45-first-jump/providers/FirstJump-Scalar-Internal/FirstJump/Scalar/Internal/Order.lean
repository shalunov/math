import FirstJump.Scalar.Internal.Graph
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


/-- Lexicographic order, with the first differing bit made explicit. -/
def Earlier (X Y : Real M) := ∃ i, Agree X Y i ∧ bit X i = 0 ∧ bit Y i = 1
def Separated (X Y : Real M) := ∃ i, S (rank X i) < rank Y i
def NonDyadic (X : Real M) := ∀ i, (∃ j, i ≤ j ∧ bit X j = 0) ∧ (∃ k, i ≤ k ∧ bit X k = 1)
def Least (K : Real M → Prop) (X : Real M) := K X ∧ ∀ Y, K Y → ¬ Earlier Y X
def Pull (R T : Real M) (K : Real M → Prop) (X : Real M) := ∃ Y, K Y ∧ Graph R T X Y

theorem rank_persists (a : rank X n < rank Y n) (h : n ≤ m) : rank X m < rank Y m := by
  obtain ⟨t,rfl⟩ := apart h
  exact tll (rank_grow X a t) (rank_lower Y _ _)

theorem earlier_rank (a : Earlier X Y) : ∃ n, rank X n < rank Y n := by
  obtain ⟨i,v,h,g⟩ := a
  refine ⟨S i,?_⟩
  rw [rank_next,rank_next,appendBit,appendBit,h,g,rank_agree v,ite_eq_left rfl,ite_eq_right nz]
  exact next _

theorem trichotomy (X Y : Real M) : X = Y ∨ Earlier X Y ∨ Earlier Y X := by
  by_cases e : ∀ i, bit X i = bit Y i
  · left
    apply Real.by_mem
    intro i
    rw [← bit_one,← bit_one,e _]
  right
  have p : LocalPred M (fun i => bit X i ≠ bit Y i) :=
    fun v => ((bitD (RV.const _) v).eq (bitD (RV.const _) v)).neg
  obtain ⟨i,h,v⟩ := Machine.least (P:=fun i => bit X i ≠ bit Y i)
    (p (Num.norm (V.root _))) (Classical.not_forall.mp e)
  have a : Agree X Y i := fun j k => not_not.mp (v j k)
  have b (Z : Real M) : bit Z i = 0 ∨ bit Z i = 1 := by unfold bit;split <;> simp
  rcases b X with u|u <;> rcases b Y with w|w
  · exact (h (u.trans w.symm)).elim
  · exact .inl ⟨i,a,u,w⟩
  · exact .inr ⟨i,fun j k => (a j k).symm,w,u⟩
  exact (h (u.trans w.symm)).elim

theorem earlier_of_rank (a : rank X n < rank Y n) : Earlier X Y := by
  rcases trichotomy X Y with rfl|v|v
  · exact (ir _ a).elim
  · exact v
  obtain ⟨i,b⟩ := earlier_rank v
  exact (ir _ (trans (rank_persists a (leP n i)) (rank_persists b (leQ n i)))).elim

theorem earlier_separated (a : Earlier X Y) (v : NonDyadic X ∨ NonDyadic Y) : Separated X Y := by
  obtain ⟨n,h⟩ := earlier_rank a
  rcases v with v|v
  · obtain ⟨i,l,e⟩ := (v n).1
    refine ⟨S i,?_⟩
    rw [rank_next X,appendBit,e,ite_eq_left rfl]
    exact tll (evlt (rank_persists h l)) (rank_interval Y i).1
  obtain ⟨i,l,e⟩ := (v n).2
  refine ⟨S i,?_⟩
  rw [rank_next Y,appendBit,e,ite_eq_right nz,ss]
  exact llt (rank_interval X i).2 (evlt (rank_persists h l))

theorem grow_gap (a : Separated X Y) : ∃ n, S (rank X n) ⊞ quad 1 ≤ rank Y n := by
  obtain ⟨n,h⟩ := a
  let p : N M := S (S 0)
  have e : pow p = quad (1 : N M) := by
    unfold pow p
    rw [stretch_s,stretch_s,stretch_zero];rfl
  refine ⟨n ⊞ p,?_⟩
  have r := ll (times_mono (Sle.mpr h) (pow p)) (rank_refines Y n p).1
  rw [plus_one (S _),add_times,unit_times] at r
  exact ll (sum_mono (rank_refines X n p).2 (.inl e.symm)) r

theorem quad_mul (x : N M) : quad 1 ⊠ x = quad x := by
  simp only [quad,add_times,unit_times]

theorem quad_gt (v : 0 < x) : x < quad x := by
  have p := strictR x v
  rw [p0] at p
  exact tll p (leP _ _)

theorem large (v : 0 < x) :
    x ⊞ (quad x ⊞ quad x) < quad 1 ⊠ triple x := by
  rw [quad_mul,show quad (triple x) = quad x ⊞ (quad x ⊞ quad x) by unfold triple quad;ac_rfl,
    comm x,comm (quad x) (quad x ⊞ quad x)]
  exact strictR _ (quad_gt v)

theorem large' (v : 0 < x) : five x ⊞ x < quad 1 ⊠ quad x := by
  rw [quad_mul]
  have w : x ⊞ x < quad x := by
    have p := tll v (leP x x)
    have q := strictR (x ⊞ x) p
    rwa [p0] at q
  rw [five,add_assoc]
  exact tll (strictR _ w) (leP _ _)

theorem separation_forward (h : Graph R T X W) (k : Graph R T Y V) (v : Separated X Y) :
    Separated W V := by
  obtain ⟨n,g⟩ := grow_gap v
  refine ⟨n,(split_lt _ _).resolve_right ?_⟩
  intro e
  let d := pow n
  let s := rank R n
  let t := rank T n
  let b := S (rank X n)
  let c := rank Y n
  have a : b ≤ c := ll (leP _ _) g
  have l : quad 1 ≤ c ∸ b := strip_add (a:=b) (by rw [restore a];exact g)
  have p := (two_sided a (.inr (rank_bound _ _)) (.inr (rank_bound R n))
    (.inr (rank_bound T n))).1
  have q := ll (k n).1 (times_mono (monoS e) _)
  have w : S (S (rank W n)) ⊠ scale d =
      rank W n ⊠ scale d ⊞ (scale d ⊞ scale d) := by rw [times_comm,times_s,times_s,times_comm _ (rank W n),add_assoc]
  rw [w] at q
  have r := ll (h n).2 (coefficient_width (Sle.mpr (rank_bound X n)) s t)
  have z := ll p (ll q (monoL _ r))
  rw [add_assoc] at z
  exact nlt (strip_add z) (tll (large (quarter_pos (pow_pos n))) (times_mono l _))

theorem succ_width (u : b < d) (v : s ≤ d) (w : t ≤ d) :
    numerator d (S s) (S t) (S b) ≤ numerator d s t b ⊞ (five (quarter d) ⊞ quarter d) := by
  have p := (two_sided (.inr (next b)) (Sle.mpr u) v w).2
  rw [plus_one b,Exit.cut_plus,unit_times,← plus_one] at p
  rw [← add_assoc]
  exact ll (coefficient_width (Sle.mpr u) s t) (monoL _ p)

theorem separation_reverse (h : Graph R T X W) (k : Graph R T Y V) (v : Separated W V) :
    Separated X Y := by
  obtain ⟨n,g⟩ := grow_gap v
  refine ⟨n,(split_lt _ _).resolve_right ?_⟩
  intro e
  have l := ll (times_mono g _) (ll (k n).2 (succ_width (rank_bound Y n)
    (.inr (rank_bound R n)) (.inr (rank_bound T n))))
  rw [add_times] at l
  -- Compare the target lower endpoint directly with the source lower endpoint.
  have a : rank Y n ≤ rank X n ∨ rank Y n = S (rank X n) := by
    rcases e with r|r
    · exact .inr r
    exact .inl (ltS.mp r)
  have b : numerator (pow n) (rank R n) (rank T n) (rank Y n) ≤
      numerator (pow n) (rank R n) (rank T n) (rank X n) ⊞ five (quarter (pow n)) := by
    rcases a with p|p
    · exact ll (ordered p (.inr (rank_bound X n)) (.inr (rank_bound _ _))
        (.inr (rank_bound _ _)) (refl _) (refl _)) (leP _ _)
    rw [p]
    have w := (two_sided (.inr (next (rank X n))) (Sle.mpr (rank_bound _ _))
      (.inr (rank_bound R n)) (.inr (rank_bound T n))).2
    rw [plus_one,Exit.cut_plus,unit_times,← plus_one] at w
    exact w
  have f := ll l (monoL _ (ll b (monoL _ (h n).1)))
  rw [add_assoc] at f
  have p := strip_add f
  have w := quarter_pos (pow_pos n)
  let q := quarter (pow n)
  have y : five q ⊞ (five q ⊞ q) < quad 1 ⊠ quad q := by
    rw [quad_mul,show five q ⊞ (five q ⊞ q) = (quad q ⊞ quad q) ⊞ triple q by
      unfold five triple;ac_rfl]
    have t := strictR (triple q) w
    rw [p0,show triple q ⊞ q = quad q by unfold triple quad;ac_rfl] at t
    exact strictR _ (tll t (leP _ _))
  exact nlt p y

theorem separated_ne (v : Separated X Y) : X ≠ Y := by
  rintro rfl
  obtain ⟨i,h⟩ := v
  exact nlt (.inr (next _)) h

theorem unique_preimage (v : NonDyadic X) (h : Graph R T X W) (k : Graph R T Y W) : Y = X := by
  rcases trichotomy Y X with e|e|e
  · exact e
  · exact (separated_ne (separation_forward k h (earlier_separated e (.inr v))) rfl).elim
  exact (separated_ne (separation_forward h k (earlier_separated e (.inl v))) rfl).elim

theorem unique_image (v : NonDyadic W) (h : Graph R T X W) (k : Graph R T X V) : V = W := by
  rcases trichotomy V W with e|e|e
  · exact e
  · exact (separated_ne (separation_reverse k h (earlier_separated e (.inr v))) rfl).elim
  exact (separated_ne (separation_reverse h k (earlier_separated e (.inl v))) rfl).elim

theorem least_pullback {K : Real M → Prop} (m : Least K W) (v : NonDyadic X)
    (h : Graph R T X W) : Least (Pull R T K) X := by
  refine ⟨⟨W,m.1,h⟩,?_⟩
  rintro Y ⟨V,a,k⟩ e
  obtain ⟨i,l⟩ := separation_forward k h (earlier_separated e (.inr v))
  exact m.2 V a (earlier_of_rank (trans (next _) l))

end FirstJump.Scalar.Internal
