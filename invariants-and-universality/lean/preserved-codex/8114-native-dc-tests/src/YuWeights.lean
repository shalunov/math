import YuDCChoices
import IU8111Compact

/-! Minimal cylinders of a model-open set, including the possible empty word.
The homogeneous denominator at depth n is 2^n. The fold doubles the old
numerator and adds one per new minimal name. -/
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8114
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {Γ : Type u} {A : Ctx M Γ}
variable {i j k : Γ → N M} {x y : Γ → Real M} {f g : Γ → M.obj}

def First (U : Real M) (n : N M) (a : Real M) :=
  stage U 0 n a ∧ ∀ m, m < n → ¬stage U 0 m a

def Words (U : Real M) (n : N M) := slice (First U n) n

theorem firstD (u : RV A x) (b : Num A i) (c : RV A y) :
    D A (fun z => First (x z) (i z) (y z)) := by
  apply D.and (stageD u (Num.const _) b c)
  apply D.allN
  let m := Num.norm (V.last A)
  exact (m.lt b.up).imp (stageD u.up (Num.const _) m c.up).neg

theorem firstR (U : Real M) (n : N M) : Region M (First U n) :=
  fun a => firstD (RV.const U) (Num.const _) a

theorem firstL (U : Real M) (n : N M) : Local n (First U n) :=
  fun a b h e => ⟨stageL _ _ _ a b h e.1,fun m l =>
    (stageL U 0 m).neg a b (h.mono (.inr l)) (e.2 m l)⟩

theorem wordsD (u : RV A x) (b : Num A i) (c : Num A j) :
    D A (fun z => Words (x z) (i z) (j z)) := by
  apply D.exR
  let a := RV.view (V.last A)
  exact (c.up.eq (cylD a b.up)).and (firstD u.up b.up a)

theorem weightD (u : RV A x) (b : Num A i) :
    Num A (fun z => count (Words (x z) (i z))) :=
  countD (P:=fun z => Words (x z) (i z)) (wordsD u.up b.up (Num.norm (V.last _)))

theorem word_reads {U a : Real M} {n w : N M}
    (d : Words U n w) (h : InCyl a w) : First U n a ∧ Cyl a n = w := by
  obtain ⟨b,rfl,e⟩ := d
  exact ⟨firstL _ _ b a (agreeCyl h) e,(cyl_eq (agreeCyl h)).symm⟩

theorem prefix_free {U a : Real M} {n m w v : N M}
    (d : Words U n w) (e : Words U m v) (h : InCyl a w) (t : InCyl a v) :
    n = m ∧ w = v := by
  obtain ⟨p,r⟩ := word_reads d h
  obtain ⟨q,s⟩ := word_reads e t
  have eq := anti ((total n m).resolve_right fun u => p.2 m u q.1)
    ((total m n).resolve_right fun u => q.2 n u p.1)
  exact ⟨eq,by rw [← r,← s,eq]⟩

theorem words_exact (U a : Real M) :
    OpenAt U 0 a ↔ ∃ n w, Words U n w ∧ InCyl a w := by
  constructor
  · intro h
    obtain ⟨n,d⟩ := Machine.least (P:=fun j => stage U 0 j a)
      (stageD (RV.const _) (Num.const _) (Num.norm (V.root M)) (RV.const _))
      ((covered U a 0).mp h)
    exact ⟨n,_,⟨a,rfl,d⟩,own a n⟩
  rintro ⟨_,_,d,e⟩
  exact stage_open a (word_reads d e).1.1

def addLevel (U : Real M) (m c : N M) :=
  plus (plus c c) (count (Words U (S m)))

def weight (U : Real M) (n : N M) :=
  iter (count (Words U 0)) (addLevel U) n

theorem stepWeight (U : Real M) : Step (addLevel U) :=
  fun m c => (c.add c).add (weightD (RV.const U) m.s)

theorem weightNum (u : RV A x) (b : Num A i) :
    Num A (fun z => weight (x z) (i z)) := by
  apply Num.iter (s:=fun z => addLevel (x z)) (weightD u (Num.const _)) b
  let c := Num.norm (V.last A.up)
  exact (c.add c).add (weightD u.up.up (Num.norm (V.last A)).up.s)

theorem weight_exact (U : Real M) (n : N M) : weight U n = charge U 0 n := by
  apply D.ind (r:=fun m => weight U m = charge U 0 m) _ _ _ n
  · let t := Num.norm (V.root M)
    exact (weightNum (RV.const U) t).eq (chargeD (RV.const U) (Num.const 0) t)
  · have h : First U 0 = stage U 0 0 := by
      funext a
      exact propext ⟨And.left,fun v => ⟨v,fun m e => (lt0 _ e).elim⟩⟩
    rw [weight,iter_zero _ (stepWeight _),Words,h]
    rfl
  intro i ih
  have s : ∀ a, stage U 0 (S i) a ↔ stage U 0 i a ∨ First U (S i) a := by
    intro a
    constructor
    · intro h
      by_cases e : stage U 0 i a
      · exact .inl e
      exact .inr ⟨h,fun j l p => e (stage_mono (ltS.mp l) a p)⟩
    exact fun v => v.elim (stage_mono (.inr (next i)) _) And.left
  change weight U (S i) = size (stage U 0 (S i)) (S i)
  rw [size_add (stageR _ _ _) (firstR _ _) ((stageL U 0 i).upward (.inr (next i)))
    (fun _ a b => b.2 i (next i) a) s,size_succ (stageR _ _ _) (stageL _ _ _)]
  rw [weight,iter_succ _ (stepWeight _),addLevel]
  unfold weight at ih
  rw [ih]
  rfl

theorem kraft (U : Real M) (n : N M) : weight U n ≤ pow n := by
  rw [weight_exact]
  exact charge_le _ _ _

/-- The largest grid point reached by a finite subunion. The extra unit
is an upper bound even when the exact cut lies on a grid boundary. -/
def Grid (U : Real M) (k b : N M) :=
  (∃ n, Reaches U 0 k b n) ∧ ¬∃ n, Reaches U 0 k (S b) n

def lower (U : Real M) (k : N M) := minim (Grid U k)

theorem gridD (u : RV A x) (b : Num A i) (c : Num A j) :
    D A (fun z => Grid (x z) (i z) (j z)) := by
  let m := Num.norm (V.last A)
  apply D.and
  · apply D.exN
    exact reachesD u.up (Num.const 0) b.up c.up m
  apply D.neg
  apply D.exN
  exact reachesD u.up (Num.const 0) b.up c.s.up m

theorem lowerNum (u : RV A x) (b : Num A i) :
    Num A (fun z => lower (x z) (i z)) := by
  apply minD
  exact gridD u.up b.up (Num.norm (V.last _))

theorem grid_lower (U : Real M) (k : N M) : Grid U k (lower U k) := by
  obtain ⟨m,a,e,v⟩ := near_stage U 0 k
  exact (min_spec (P:=Grid U k) (fun t => gridD (RV.const _) (Num.const _) t)
    ⟨a,⟨m,e⟩,v⟩).1

theorem decreasing (U : Real M) (k : N M) :
    S (lower U (S k)) ≤ plus (S (lower U k)) (S (lower U k)) := by
  apply Sle.mpr
  apply (split_lt _ _).resolve_right
  intro h
  obtain ⟨n,e⟩ := (grid_lower U (S k)).1
  have v := ll (stretch_mono n h) e
  unfold Reaches at v
  rw [stretch_add,stretch_s] at v
  exact (grid_lower U k).2 ⟨n,cancel_stretch (n:=1) (by
    simpa only [show (1 : N M) = S 0 from rfl,stretch_s,stretch_zero] using v)⟩

theorem increasing (U : Real M) (k : N M) :
    plus (lower U k) (lower U k) ≤ lower U (S k) := by
  apply (total _ _).resolve_right
  intro h
  obtain ⟨n,e⟩ := (grid_lower U k).1
  apply (grid_lower U (S k)).2
  refine ⟨n,ll (stretch_mono n (Sle.mpr h)) ?_⟩
  rw [stretch_add,stretch_s]
  exact sum_mono e e

theorem fair_approximation (U : Real M) :
    ∃ L H : M.obj, Graph (lower U) L ∧ Graph (fun k => S (lower U k)) H ∧
      ∀ k : N M, val M H k = S (val M L k) ∧
        val M H (S k) ≤ plus (val M H k) (val M H k) ∧
        plus (val M L k) (val M L k) ≤ val M L (S k) ∧
        (∃ n, stretch (val M L k) n ≤ stretch (weight U n) k) ∧
        (∀ n, stretch (weight U n) k ≤ stretch (val M H k) n) ∧
        Digit U k (val M L k) := by
  have d := lowerNum (RV.const U) (Num.norm (V.root M))
  obtain ⟨L,l⟩ := graph_exists (t:=lower U) d
  obtain ⟨H,h⟩ := graph_exists (t:=fun k => S (lower U k)) d.s
  refine ⟨L,H,l,h,fun k => ?_⟩
  simp only [l.val_eq,h.val_eq,weight_exact]
  have t := grid_lower U k
  have v : Cap U k (S (lower U k)) :=
    fun n => (total _ _).resolve_right fun e => t.2 ⟨n,le_of_lt e⟩
  exact ⟨trivial,decreasing U k,increasing U k,t.1,v,t.1,v⟩

/-- DC selects real codes for simultaneous approximation problems.
Both dyadic graphs are obtained from the selected internal code. -/
theorem choose_approximations (dc : DC M) {P : N M → Real M → Prop}
    (d : ChoiceDef M P) (h : ∀ i, ∃ U, P i U) :
    ∃ H, RealChoices P H ∧ ∀ i : N M,
      let U := view M (read M H i.v)
      P i U ∧ ∃ L R, Graph (lower U) L ∧ Graph (fun k => S (lower U k)) R ∧
        ∀ k, Digit U k (val M L k) ∧ val M R (S k) ≤ plus (val M R k) (val M R k) := by
  obtain ⟨_,H,s,_⟩ := finite_choice_chain dc d h
  refine ⟨H,s,fun i => ?_⟩
  obtain ⟨r,e,p⟩ := s.2 i
  rw [e,view_eq]
  obtain ⟨L,R,l,g,v⟩ := fair_approximation r
  exact ⟨p,L,R,l,g,fun k => ⟨(v k).2.2.2.2.2,(v k).2.1⟩⟩

end IU8114
