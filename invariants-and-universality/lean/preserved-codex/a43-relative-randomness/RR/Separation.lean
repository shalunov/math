import RR.Mass
open Set MeasureTheory Filter
open InvariantsUniversality.JPCube (fairHaar)
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.Chapter8.YuRawCone8114.Numerical
open RR.Enum RR.Transport
namespace RR.Separation
noncomputable section
open scoped Classical Topology

theorem weaken {g : ℕ →. ℕ} (h : Nat.RecursiveIn ∅ g) (O : Set (ℕ →. ℕ)) :
    Nat.RecursiveIn O g := by
  induction h with
  | zero => exact .zero
  | succ => exact .succ
  | left => exact .left
  | right => exact .right
  | oracle _ h => exact False.elim h
  | pair _ _ a b => exact .pair a b
  | prec _ _ a b => exact .prec a b
  | comp _ _ a b => exact .comp a b
  | rfind _ a => exact .rfind a

def accept (D : ℕ → ℕ → Prop) (X : Record) (p : ℕ) :=
  ∃ j < p.unpair.2, D p.unpair.1 j ∧ mask j.unpair.1 ⊆ X

def reject (D : ℕ → ℕ → Prop) (X : Record) (p : ℕ) :=
  ∀ j < p.unpair.2, ¬ D p.unpair.1 j ∨ ∃ i ∈ mask j.unpair.1,
    ∃ b : ℕ, b ≠ i.unpair.2 ∧ Nat.pair i.unpair.1 b ∈ X

theorem conflict (D : ℕ → ℕ → Prop) (x : Tape) (p : ℕ) :
    reject D (graph x) p ↔ ¬ accept D (graph x) p := by
  constructor
  · rintro h ⟨j,l,v,w⟩
    obtain ⟨i,hi,b,hb,u⟩ := (h j l).resolve_left (not_not.mpr v)
    have e : i.unpair.2 = tapeNat x i.unpair.1 := w hi
    exact hb (((graph_pair _ _ _).mp u).trans e.symm)
  intro h j l
  by_cases v : D p.unpair.1 j
  · have u : ¬mask j.unpair.1 ⊆ graph x := fun a => h ⟨j,l,v,a⟩
    obtain ⟨i,hi,ne⟩ := Set.not_subset.mp u
    exact Or.inr ⟨i,hi,_,fun e => ne e.symm,(graph_pair _ _ _).mpr rfl⟩
  exact Or.inl v

theorem tests (D : ℕ → ℕ → Prop) (d : Dec (fun p => D p.unpair.1 p.unpair.2)) :
    Test (accept D) ∧ Test (reject D) := by
  have u : Dec (fun p => D p.unpair.1.unpair.1 p.unpair.2) := by
    intro O
    simpa only [Nat.unpair_pair] using (d O).reindex (.pair (projL .left) .right)
  constructor
  · unfold accept
    apply test_ex
    apply Test.and (test_check (fun _ => Check.lt .right (projR .left)))
    apply Test.and (test_check u)
    simp only [Set.subset_def]
    apply Test.small _ (fun _ => projL .right)
    exact test_mem fun _ => .right
  unfold reject
  apply test_all (fun _ => .right)
  apply Test.or (test_check (fun O => (u O).not))
  apply test_ex
  apply Test.and (test_check (fun _ => bit (projL (projR .left)) .right))
  apply test_ex
  exact (test_check (fun _ => (Check.eq .right (projR (projR .left))).not)).and
    (test_mem fun _ => .pair (projL (projR .left)) .right)

theorem exhaustion {P : Record → ℕ → Prop} (h : Test P) :
    ∃ D, Test (accept D) ∧ Test (reject D) ∧
      ∀ X k, P X k ↔ ∃ t, accept D X (Nat.pair k t) := by
  obtain ⟨T,u,e⟩ := (listed_iff _).mpr h
  obtain ⟨V,v,q⟩ := u ∅
  let D (k j : ℕ) := V (Nat.pair j.unpair.1 k) j.unpair.2
  have d : Dec (fun p => D p.unpair.1 p.unpair.2) := by
    intro O
    have w : Check O (fun p => V p.unpair.1 p.unpair.2) := weaken v _
    simpa only [D,Nat.unpair_pair] using
      w.reindex (.pair (.pair (projL .right) .left) (projR .right))
  refine ⟨D,(tests D d).1,(tests D d).2,fun X k => ?_⟩
  change k ∈ {i | P X i} ↔ _
  rw [e X k]
  simp only [q,accept,D,Nat.unpair_pair]
  constructor
  · rintro ⟨m,⟨n,x⟩,a⟩
    exact ⟨Nat.pair m n + 1, Nat.pair m n,by omega,by simpa using And.intro x a⟩
  exact fun ⟨_,_,_,b,c⟩ => ⟨_,⟨_,b⟩,c⟩

def bad (Θ Ψ : Record → Record) (X : Record) : Set Tape :=
  {r | ¬∃ y, Θ (columns X (graph r)) = graph y ∧ Ψ (graph y) = X}

def Good (Θ Ψ : Record → Record) (X : Record) :=
  fairHaar.real (bad Θ Ψ X) < 1/10

def large (P : Record → ℕ → Prop) (X : Record) (p : ℕ) :=
  (3:ℝ) < 4 * fairHaar.real (Mass.event P X p)

theorem large_test {P : Record → ℕ → Prop} (h : Test P) : Test (large P) := by
  have u := Mass.threshold_test h (a:=fun _ => 3) (b:=fun _ => 4)
    (fun _ => .const 3) (fun _ => .const 4)
  exact u.congr (by intro X i; norm_num [large])

theorem big {Θ Ψ : Record → Record} {X : Record} (h : Good Θ Ψ X) (E : Set Tape)
    (e : ∀ r, r ∉ bad Θ Ψ X → r ∈ E) : (3:ℝ) < 4 * fairHaar.real E := by
  have u : E ∪ bad Θ Ψ X = univ :=
    Set.eq_univ_of_forall fun r => or_iff_not_imp_right.mpr (e r)
  have m := measureReal_union_le (μ:=fairHaar) E (bad Θ Ψ X)
  rw [u] at m
  simp only [probReal_univ] at m
  unfold Good at h
  linarith

theorem incompatible {Θ Ψ : Record → Record} {X : Record} (h : Good Θ Ψ X)
    (E V : Set Tape) (m : MeasurableSet V) (e : E ∩ V ⊆ bad Θ Ψ X)
    (l : 3 < 4 * fairHaar.real E) (r : 3 < 4 * fairHaar.real V) : False := by
  have q := measureReal_union_add_inter (μ:=fairHaar) (s:=E) m
  have a := measureReal_mono (μ:=fairHaar) (Set.subset_univ (E ∪ V))
  have b := measureReal_mono (μ:=fairHaar) e
  simp only [probReal_univ] at a
  unfold Good at h
  linarith

/-- Uniform positive tests on the entire class. The programs have no
decision procedure for membership in that class. -/
theorem separate {Θ Ψ : Record → Record} (ht : Operator Θ) (hp : Operator Ψ)
    {P : Record → ℕ → Prop} (p : Test P) :
    ∃ U V, Test U ∧ Test V ∧ ∀ X, Good Θ Ψ X → ∀ k,
      (P X k ↔ ∃ t, U X (Nat.pair k t)) ∧
      (∀ t, U X (Nat.pair k t) → ¬ V X (Nat.pair k t)) ∧
      (¬ P X k → ∀ t, V X (Nat.pair k t)) := by
  obtain ⟨D,da,db,d⟩ := exhaustion (P:=fun Z k => P (Ψ Z) k) (Operator.comp (F:=fun X => {k | P X k}) (G:=Ψ) p hp)
  let A (Z : Record) := accept D (Θ Z)
  let B (Z : Record) := reject D (Θ Z)
  have a : Test A := Operator.comp (F:=fun X => {k | accept D X k}) (G:=Θ) da ht
  have b : Test B := Operator.comp (F:=fun X => {k | reject D X k}) (G:=Θ) db ht
  refine ⟨large A,large B,large_test a,large_test b,fun X h k => ?_⟩
  have w (r : Tape) (u : r ∉ bad Θ Ψ X) : ∃ y, Θ (columns X (graph r)) = graph y ∧
      Ψ (graph y) = X := not_not.mp u
  have ne (t : ℕ) (hu : large A X (Nat.pair k t)) (hv : large B X (Nat.pair k t)) :
      False := by
    apply incompatible h _ _ (Mass.event_meas b X (Nat.pair k t)) _ hu hv
    intro r hr
    by_contra z
    obtain ⟨y,e,_⟩ := w r z
    change accept D (Θ (columns X (graph r))) _ ∧ reject D (Θ (columns X (graph r))) _ at hr
    rw [e,conflict] at hr
    exact hr.2 hr.1
  have no (n : ¬ P X k) (t : ℕ) : large B X (Nat.pair k t) := by
    apply big h
    intro r g
    obtain ⟨y,e,q⟩ := w r g
    change reject D (Θ (columns X (graph r))) _
    rw [e,conflict]
    exact fun v => n (q ▸ (d _ _).mpr ⟨t,v⟩)
  refine ⟨⟨fun u => ?_,fun ⟨t,v⟩ => by_contra fun n => ne t v (no n t)⟩,ne,no⟩
  let E (t : ℕ) := Mass.event A X (Nat.pair k t)
  have g : (3:ℝ) < 4 * fairHaar.real (⋃ t, E t) := by
    apply big h
    intro r hr
    obtain ⟨y,e,q⟩ := w r hr
    obtain ⟨t,j⟩ := (d (graph y) k).mp (by rwa [q])
    refine Set.mem_iUnion.mpr ⟨t,?_⟩
    change accept D (Θ (columns X (graph r))) _
    rwa [e]
  have m : Monotone E := by
    intro i j le r
    simp only [E,Mass.event,Set.mem_ofPred_eq,A,accept,Nat.unpair_pair]
    exact fun ⟨l,h1,h2⟩ => ⟨l,h1.trans_le le,h2⟩
  have v := tendsto_measure_iUnion_atTop (μ:=fairHaar) m
  have t := (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp v
  exact ((t.const_mul (4:ℝ)).eventually (lt_mem_nhds g)).exists

end
end RR.Separation

namespace RR.Separation
open scoped Classical

def side (U V : Record → ℕ → Prop) (δ : ℕ) (X : Record) (k : ℕ) :=
  ∃ i, U X (Nat.pair k i) ∧ ∀ j < i+δ, V X (Nat.pair k j)

theorem side_test {U V : Record → ℕ → Prop} (u : Test U) (v : Test V) (δ : ℕ) :
    Test (side U V δ) := by
  unfold side
  apply test_ex
  apply Test.and
  · simpa only [Nat.pair_unpair] using u
  apply test_all (fun _ => .sum .right (.const δ))
  exact v.sub fun _ => .pair (projL .left) .right

/-- Simultaneous insertion. N is an open code for the complement of a
closed set. The two output tests are disjoint on the indicated class. -/
theorem insert {Θ Ψ : Record → Record} (ht : Operator Θ) (hp : Operator Ψ)
    {P N : Record → ℕ → Prop} (p : Test P) (n : Test N)
    (cover : ∀ X, Good Θ Ψ X → ∀ k, P X k ∨ N X k) :
    ∃ L R, Test L ∧ Test R ∧ ∀ X, Good Θ Ψ X → ∀ k,
      (¬N X k → L X k) ∧ (L X k → ¬R X k) ∧ (¬R X k → P X k) := by
  obtain ⟨U,V,u,v,a⟩ := separate ht hp p
  obtain ⟨W,Z,w,z,b⟩ := separate ht hp n
  refine ⟨side U Z 0,side W V 1,side_test u z _,side_test w v _,fun X h k => ?_⟩
  obtain ⟨eq,ne,no⟩ := a X h k
  obtain ⟨eq',ne',no'⟩ := b X h k
  refine ⟨?_,?_,?_⟩
  · intro c
    have f := (cover X h k).resolve_right c
    obtain ⟨i,d⟩ := eq.mp f
    exact ⟨i,d,fun j _ => no' c j⟩
  · rintro ⟨i,s,q⟩ ⟨j,t,r⟩
    rcases lt_or_ge j i with l|l
    · exact ne' j t (q j l)
    exact ne i s (r i (by omega))
  intro t
  by_contra g
  have d := eq'.mp ((cover X h k).resolve_left g)
  obtain ⟨j,q⟩ := d
  exact t ⟨j,q,fun i _ => no g i⟩

end RR.Separation
