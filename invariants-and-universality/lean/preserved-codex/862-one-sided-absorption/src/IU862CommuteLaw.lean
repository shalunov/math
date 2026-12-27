import IU862CommuteWeave

open IU16410 IU823FO IU882 Classical
noncomputable section
namespace IU862.Native.Arithmetic
open IU862.Native.Iteration IU862.Native.Iteration.Raw
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 4300000
set_option maxRecDepth 6200

def WeaveLaw (M : Model.{u}) (Q R : M.obj) (n : N M) :=
  ∀ E, (Big M (read M R (ev n).v) fun x => M.mem x E) ↔
    (Big M (read M Q n.v) fun x => Big M (read M Q n.v) fun y =>
      M.mem (Weave M (ev n).v x y) E)

theorem dWeaveLaw (Q R : M.obj) {n : Γ → N M} (dn : Num A n) :
    D A (fun t => WeaveLaw M Q R (n t)) := by
  let i := (dn.add dn).v
  apply D.all
  apply D.iff
  · apply dBigVar ((V.const R).rd i.up)
    exact (V.last _).mem (V.last A).up
  · apply dBigVar ((V.const Q).rd dn.up.v)
    apply dBigVar ((V.const Q).rd dn.up.up.v)
    exact (vWeave i.up.up.up (V.last A.up).up (V.last _)).mem (V.last A).up.up

theorem weaveLaw_test {Q R : M.obj} {n : N M}
    (q : Ultra M (Arrays M n.v) (read M Q n.v))
    (r : Ultra M (Arrays M (ev n).v) (read M R (ev n).v))
    (h : WeaveLaw M Q R n) {p : M.obj → Prop} (d : D (base M) p) :
    Big M (read M R (ev n).v) p ↔
      Big M (read M Q n.v) fun x => Big M (read M Q n.v) fun y =>
        p (Weave M (ev n).v x y) := by
  obtain ⟨E,e⟩ := sep (Arrays M (ev n).v) d
  refine Iff.trans ?_ ((h E).trans ?_)
  · exact big_congr r fun x hx => by rw [e,and_iff_right hx]
  · exact big_congr q fun x hx => big_congr q fun y hy =>
      by rw [e,and_iff_right (weaveFinite hx hy)]

theorem weaveLaw_all {Q R W : M.obj} (qf : FiniteTensorRoster M Q W)
    (rf : FiniteTensorRoster M R (Weave M M.omega W W))
    (c : ∀ i j : N M, Cross M (read M W i.v) (read M W j.v)) (n : N M) :
    WeaveLaw M Q R n := by
  have q := qf.2.2.1
  have w := qf.2.2.2.1
  have step := qf.2.2.2.2.1
  have r := rf.2.2.1
  have rstep := rf.2.2.2.2.1
  apply D.ind (r:=WeaveLaw M Q R) (dWeaveLaw Q R (Num.norm (V.root M))) _ _ n
  · intro E
    rw [ev0,bigDiracZero (r 0),bigDiracZero (q 0),bigDiracZero (q 0)]
    have h := weaveExt (n:=(0 : N M)) (x:=M.empty) (y:=M.empty)
      (by rw [ev0]; exact empty_array M)
      (fun i hi => (lt0 i hi).elim) (fun i hi => (lt0 i hi).elim)
    rw [ev0] at h
    exact iff_of_eq (congrArg (fun z => M.mem z E) h)
  · intro i ih E
    let v := read M W i.v
    let P := fun z a b => M.mem (Append M (S (ev i)) (Append M (ev i) z a) b) E
    have a := rstep (ev i)
    have b := rstep (S (ev i))
    rw [weaveReadE] at a
    rw [weaveReadO] at b
    rw [evS]
    refine (extended_test (r _) (w i) (r _) b ((V.root M).mem (V.const E))).trans ?_
    have d : D (base M) (fun z => Big M v fun b =>
        M.mem (Append M (S (ev i)) z b) E) := by
      apply dBig
      exact (vAppend (Num.const _) (V.root M).up (V.last _)).mem (V.const E)
    refine (extended_test (r _) (w i) (r _) a d).trans ?_
    have dp : D (base M) (fun z => Big M v fun a => Big M v (P z a)) := by
      apply dBig; apply dBig
      exact (vAppend (Num.const _) (vAppend (Num.const _) (V.root M).up.up
        (V.last (base M)).up) (V.last _)).mem (V.const E)
    refine (weaveLaw_test (q i) (r _) ih dp).trans ?_
    let F := fun x y => M.mem (Weave M (S (S (ev i))).v x y) E
    have dF : D (base M) (fun x => Big M (read M Q (S i).v) (F x)) := by
      apply dBig
      exact (vWeave (V.const _) (V.root M).up (V.last _)).mem (V.const E)
    refine Iff.trans ?_ (extended_test (q i) (w i) (q _) (step i) dF).symm
    apply big_congr (q i)
    intro x hx
    have move := (cross_prefix qf (w i) (c i) i).test (w i) (q i)
      (fun a y => Big M v (P (Weave M (ev i).v x y) a)) (by
        apply dBig
        exact (vAppend (Num.const _) (vAppend (Num.const _)
          (vWeave (V.const _) (V.const x) (vSecond (V.root M)).up)
          (vFirst (V.root M)).up) (V.last _)).mem (V.const E))
    refine move.symm.trans ?_
    apply big_congr (w i)
    intro a ha
    refine Iff.trans ?_ (extended_test (q i) (w i) (q _) (step i)
      (p:=F (Append M i x a)) ((vWeave (V.const _) (V.const _) (V.root M)).mem (V.const E))).symm
    apply big_congr (q i)
    intro y hy
    apply big_congr (w i)
    intro b hb
    unfold P F
    rw [weaveAppend hx hy ha hb,evS]

theorem Cross.reverse {X Y U W : M.obj} (h : Cross M U W)
    (u : Ultra M X U) (w : Ultra M Y W) : Cross M W U := by
  intro H
  exact (h.test u w (fun x y => M.atPair H y x)
    (((vSecond (V.root M)).ord (vFirst (V.root M))).mem (V.const H))).symm

theorem prefixCommutes {Q W : M.obj} (qf : FiniteTensorRoster M Q W)
    (c : ∀ i j : N M, Cross M (read M W i.v) (read M W j.v)) (n : N M) :
    Commutes M (read M Q n.v) := by
  have q := qf.2.2.1
  have w := qf.2.2.2.1
  exact cross_prefix qf (q n) (fun i => (cross_prefix qf (w i) (c i) n).reverse (w i) (q n)) n

theorem weaveFullMem {x y : M.obj}
    (hx : M.mem x (Arrays M M.omega)) (hy : M.mem y (Arrays M M.omega)) :
    M.mem (Weave M M.omega x y) (Arrays M M.omega) :=
  (arrays_spec _ _).mpr (weaveMaps ((arrays_spec _ _).mp hx) ((arrays_spec _ _).mp hy))

theorem weaveRestrict (n : N M) {x y : M.obj}
    (hx : M.mem x (Arrays M M.omega)) (hy : M.mem y (Arrays M M.omega)) :
    Restrict M (ev n).v (Weave M M.omega x y) =
      Weave M (ev n).v (Restrict M n.v x) (Restrict M n.v y) := by
  apply weaveExt
  · have h := prefixRestriction_map (nat_sub_omega (ev n))
    rw [← h.2 _ (weaveFullMem hx hy)]
    exact h.1.2 _ (weaveFullMem hx hy)
  · intro i h
    have l : ev i < ev n := llt (.inr (next _)) (evlt h)
    rw [at_read (restrict_graph _ _) l,weaveReadE,at_read (restrict_graph _ _) h]
  · intro i h
    rw [at_read (restrict_graph _ _) (evlt h),weaveReadO,at_read (restrict_graph _ _) h]

theorem even_initial {U Q W : M.obj} (u : Ultra M (Arrays M M.omega) U)
    (f : FiniteTensorRoster M Q W) (init : ∀ n : N M,
      Pushes M (Arrays M M.omega) U (Arrays M (ev n).v)
        (read M Q (ev n).v) (PrefixRestriction M (ev n).v M.omega)) :
    InitialLaw M U Q := by
  intro n E e
  have i := prefixRestriction_map (nat_sub_omega n)
  have j := prefixRestriction_map (nat_sub_omega (ev n))
  have l : n ≤ ev n := leP n n
  have m := prefixRestriction_map (nat_sub_of_le l)
  have q := f.2.2.1 (ev n)
  rw [f.2.2.2.2.2 n _ l E e,push_inv_big q m.1,push_inv_big u i.1]
  refine (big_pull u q j.1 (init n)
    (((V.const (PrefixRestriction M n.v (ev n).v)).rd (V.root M)).mem (V.const E))).trans ?_
  exact big_congr u fun x hx => by
    rw [m.2 _ (j.1.2 _ hx),j.2 _ hx,restrict_restrict _ (nat_sub_of_le l),i.2 _ hx]

def weaveOrder (M : Model.{u}) (s : Prop) (I x y : M.obj) :=
  if s then Weave M I y x else Weave M I x y

theorem vWeaveOrder (s : Prop) (I : M.obj) {x y : Γ → M.obj} (dx : V A x) (dy : V A y) :
    V A (fun t => weaveOrder M s I (x t) (y t)) := by
  unfold weaveOrder
  by_cases h : s
  · simp only [h,ite_true]; exact vWeave (V.const _) dy dx
  · simp only [h,ite_false]; exact vWeave (V.const _) dx dy

theorem weaveOrder_mem (s : Prop) {x y : M.obj} (hx : M.mem x (Arrays M M.omega))
    (hy : M.mem y (Arrays M M.omega)) :
    M.mem (weaveOrder M s M.omega x y) (Arrays M M.omega) := by
  unfold weaveOrder
  split
  · exact weaveFullMem hy hx
  · exact weaveFullMem hx hy

theorem weaveOrder_restrict (s : Prop) (n : N M) {x y : M.obj}
    (hx : M.mem x (Arrays M M.omega)) (hy : M.mem y (Arrays M M.omega)) :
    Restrict M (ev n).v (weaveOrder M s M.omega x y) =
      weaveOrder M s (ev n).v (Restrict M n.v x) (Restrict M n.v y) := by
  unfold weaveOrder
  split
  · exact weaveRestrict n hy hx
  · exact weaveRestrict n hx hy

theorem weaveOrder_law {Q R W : M.obj} (qf : FiniteTensorRoster M Q W)
    (rf : FiniteTensorRoster M R (Weave M M.omega W W))
    (c : ∀ i j : N M, Cross M (read M W i.v) (read M W j.v))
    (s : Prop) (n : N M) (E : M.obj) :
    (Big M (read M R (ev n).v) fun z => M.mem z E) ↔
      Big M (read M Q n.v) fun x => Big M (read M Q n.v) fun y =>
        M.mem (weaveOrder M s (ev n).v x y) E := by
  refine (weaveLaw_all qf rf c n E).trans ?_
  unfold weaveOrder
  by_cases h : s
  · simp only [h,ite_true]
    exact (prefixCommutes qf c n).test (qf.2.2.1 n)
      (fun x y => M.mem (Weave M (ev n).v x y) E)
      ((vWeave (V.const _) (vFirst (V.root M)) (vSecond (V.root M))).mem (V.const E))
  · simp only [h,ite_false]

/-- Two independent copies, in either quantifier order, have exactly the
interleaved independent law on every internal event. -/
theorem weave_distribution {W laws : M.obj} (ad : AD M)
    (r : GenuineRepresentingRows M laws W)
    (c : ∀ i j : N M, Cross M (read M W i.v) (read M W j.v))
    (s : Prop) {p : M.obj → Prop} (dp : D (base M) p) :
    (Big M (ActualDegreeFull M (Weave M M.omega laws laws)) p) ↔
      Big M (ActualDegreeFull M laws) fun x =>
        Big M (ActualDegreeFull M laws) fun y => p (weaveOrder M s M.omega x y) := by
  obtain ⟨Q,qf,_,u,init,_⟩ := printed_determination_by_finite_marginals_8_6_1 ad r
  obtain ⟨R,rf,_,_,_,uniq⟩ := printed_determination_by_finite_marginals_8_6_1 ad (weaveRows r)
  let X := Arrays M M.omega
  let Z := ProdObj M X X
  obtain ⟨T,t⟩ := tensor_exists u u
  obtain ⟨g,mg,eg⟩ := realize Z X (fun z => weaveOrder M s M.omega (First M z) (Second M z))
    (vWeaveOrder s M.omega (vFirst (V.root M)) (vSecond (V.root M)))
    (fun _ h => weaveOrder_mem s (first_mem h) (second_mem h))
  obtain ⟨U,u',push⟩ := push_along t.1 mg
  have formula (P : M.obj → Prop) (d : D (base M) P) :
      Big M U P ↔ Big M (ActualDegreeFull M laws) fun x =>
        Big M (ActualDegreeFull M laws) fun y => P (weaveOrder M s M.omega x y) := by
    refine (big_pull t.1 u' mg push d).trans ?_
    refine (tensor_big u u t (pullD d ((V.const g).rd (V.root M)))).trans ?_
    exact big_congr u fun x hx => big_congr u fun y hy => by
      rw [eg _ (pair_mem hx hy),first_ord,second_ord]
  have law : InitialLaw M U R := by
    apply even_initial u' rf
    intro n E e
    have q := qf.2.2.1 n
    have a := prefixRestriction_map (nat_sub_omega n)
    have b := prefixRestriction_map (nat_sub_omega (ev n))
    let F := PrefixRestriction M n.v M.omega
    let G := PrefixRestriction M (ev n).v M.omega
    let H := fun x y => M.mem (weaveOrder M s (ev n).v x y) E
    rw [← (rf.2.2.1 _).big_iff e,push_inv_big u' b.1]
    refine (weaveOrder_law qf rf c s n E).trans ?_
    have dH : D (base M) (fun x => Big M (read M Q n.v) (H x)) := by
      apply dBig
      exact (vWeaveOrder s _ (V.root M).up (V.last _)).mem (V.const E)
    refine (big_pull u q a.1 (init n) dH).trans ?_
    refine Iff.trans ?_ (formula (fun z => M.mem (read M G z) E)
      (((V.const G).rd (V.root M)).mem (V.const E))).symm
    apply big_congr u
    intro x hx
    refine (big_pull u q a.1 (init n) (p:=H (read M F x))
      ((vWeaveOrder s _ (V.const (read M F x)) (V.root M)).mem (V.const E))).trans ?_
    apply big_congr u
    intro y hy
    unfold H F G
    rw [a.2 _ hx,a.2 _ hy,b.2 _ (weaveOrder_mem s hx hy),weaveOrder_restrict s n hx hy]
  rw [← uniq U u' law]
  exact formula p dp

/-- Pairwise commutation of the single-row laws suffices for the full
independent degree law, with tests on arbitrary internal relations. -/
theorem represented_commutes_of_pairwise {W laws : M.obj} (ad : AD M)
    (r : GenuineRepresentingRows M laws W)
    (c : ∀ i j : N M, Cross M (read M W i.v) (read M W j.v)) :
    Commutes M (ActualDegreeFull M laws) := by
  intro H
  obtain ⟨_,_,_,u,_,_⟩ := printed_determination_by_finite_marginals_8_6_1 ad r
  let X := Arrays M M.omega
  let P := fun z => ∃ x y, M.mem x X ∧ M.mem y X ∧
    Weave M M.omega x y = z ∧ M.atPair H x y
  have dp : D (base M) P := by
    unfold P
    apply D.ex; apply D.ex
    let x := (V.last (base M)).up
    let y := V.last (base M).up
    exact (x.mem (V.const X)).and ((y.mem (V.const X)).and
      (((vWeave (V.const _) x y).eq (V.root M).up.up).and ((x.ord y).mem (V.const H))))
  have spec (x y : M.obj) (hx : M.mem x X) (hy : M.mem y X) :
      M.atPair H x y ↔ P (Weave M M.omega x y) := by
    refine ⟨fun h => ⟨_,_,hx,hy,rfl,h⟩,?_⟩
    rintro ⟨a,b,ha,hb,e,h⟩
    obtain ⟨rfl,rfl⟩ := weaveInjective ha hb hx hy e
    exact h
  have f := weave_distribution ad r c False dp
  have g := weave_distribution ad r c True dp
  simp only [weaveOrder,ite_false,ite_true] at f g
  refine Iff.trans ?_ (f.symm.trans (g.trans ?_))
  · exact big_congr u fun x hx => big_congr u fun y hy => spec x y hx hy
  · exact big_congr u fun y hy => big_congr u fun x hx => (spec x y hx hy).symm

theorem countable_iteration_strict_of_pairwise (ad : AD M) {F L W laws : M.obj}
    (f : WitnessBank M F) (l : Ultra M (Deg M) L) (m : Martin M L)
    (law : FactorBank M F L W) (r : GenuineRepresentingRows M laws W)
    (c : ∀ i j : N M, Cross M (read M W i.v) (read M W j.v)) :
    Strict M (Deg M) L (Arrays M M.omega) (ActualDegreeFull M laws) :=
  countable_iteration_strict_of_commutes ad f l m law r (represented_commutes_of_pairwise ad r c)

end IU862.Native.Arithmetic
end
