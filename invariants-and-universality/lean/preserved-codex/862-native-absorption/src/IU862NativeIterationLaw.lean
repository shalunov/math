import IU862NativeIteration

/-! Exact ordered finite laws of the internal absorption iteration. -/
open IU16410 IU823FO IU882 Classical
noncomputable section
namespace IU862.Native.Iteration
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 2500000
set_option maxRecDepth 4500

def Pushes (M : Model.{u}) (X U Y W g : M.obj) :=
  ∀ A, M.sub A Y → (M.mem A W ↔ M.mem (inv M X g A) U)

theorem push_inv_big {X U Y A g : M.obj} (u : Ultra M X U) (_m : Maps M X Y g) :
    M.mem (inv M X g A) U ↔ Big M U (fun x => M.mem (read M g x) A) := by
  rw [← u.big_iff (inv_sub _ _ _)]
  exact big_congr u fun i h => by rw [inv_spec,and_iff_right h]

def StageLaw (M : Model.{u}) (F L : M.obj) (n : N M) (Q T : M.obj) :=
  Ultra M (Arrays M n.v) Q ∧
  TensorLaw M (Arrays M n.v) (Deg M) Q L T ∧
  Pushes M (Deg M) L (ProdObj M (Arrays M n.v) (Deg M)) T (PrefixStateGraph M F n)

def AppMap (M : Model.{u}) (n : N M) :=
  InternalGraph M (ProdObj M (Arrays M n.v) (Deg M))
    (fun z => Append M n (First M z) (Second M z))

theorem app_map (n : N M) :
    Maps M (ProdObj M (Arrays M n.v) (Deg M)) (Arrays M (S n).v) (AppMap M n) ∧
      ∀ p y, M.mem p (Arrays M n.v) → M.mem y (Deg M) →
        read M (AppMap M n) (M.ordered p y) = Append M n p y := by
  have g := internal_graph_spec (I:=ProdObj M (Arrays M n.v) (Deg M))
    (vAppend (Num.const n) (vFirst (V.root M)) (vSecond (V.root M)))
  refine ⟨maps_of_graph g (fun z h => append_mem _ (first_mem h) (second_mem h)),?_⟩
  intro p y hp hy
  unfold AppMap
  rw [at_read g (pair_mem hp hy),first_ord,second_ord]

def ExtendLaw (M : Model.{u}) (n : N M) (Q W Q' : M.obj) :=
  ∃ K, TensorLaw M (Arrays M n.v) (Deg M) Q W K ∧
    Pushes M (ProdObj M (Arrays M n.v) (Deg M)) K (Arrays M (S n).v) Q' (AppMap M n)

theorem extend_law_exists {Q W : M.obj} (n : N M)
    (q : Ultra M (Arrays M n.v) Q) (w : Ultra M (Deg M) W) :
    ∃ Q', Ultra M (Arrays M (S n).v) Q' ∧ ExtendLaw M n Q W Q' := by
  obtain ⟨K,k⟩ := tensor_exists q w
  obtain ⟨Q',u,e⟩ := push_along k.1 (app_map (M:=M) n).1
  exact ⟨Q',u,K,k,e⟩

theorem pullD {p : M.obj → Prop} {r : M.obj → M.obj}
    (d : D (base M) p) (dr : V (base M) r) :
    D (base M) (fun x => p (r x)) := by
  refine (D.ex (r:=fun x y => y = r x ∧ p y) ?_).congr ?_
  · exact dr.and (D.pull (r:=Prod.snd) d (by
      intro v h
      rcases h with rfl|⟨x,_,rfl⟩
      · exact .inl rfl
      · exact (base M).up.param x))
  · intro x
    simp only [exists_eq_left]

/-- Pushforward of the next prefix tests every definable event, not
merely rectangles among coordinate fibers. -/
theorem extended_test {Q W Q' : M.obj} {n : N M}
    (q : Ultra M (Arrays M n.v) Q) (w : Ultra M (Deg M) W)
    (q' : Ultra M (Arrays M (S n).v) Q') (ex : ExtendLaw M n Q W Q')
    {p : M.obj → Prop} (d : D (base M) p) :
    Big M Q' p ↔ Big M Q fun b => Big M W fun y => p (Append M n b y) := by
  obtain ⟨K,k,e⟩ := ex
  have hg := app_map (M:=M) n
  refine (big_pull k.1 q' hg.1 e d).trans ?_
  refine (tensor_big q w k (pullD d ((V.const (AppMap M n)).rd (V.root M)))).trans ?_
  exact big_congr q fun b hb => big_congr w fun y hy => by rw [hg.2 b y hb hy]

theorem stage_prefix_test {F L Q T : M.obj} {n : N M}
    (f : WitnessBank M F) (l : Ultra M (Deg M) L) (stage : StageLaw M F L n Q T)
    {P : M.obj → Prop} (d : D (base M) P) :
    Big M L (fun x => P (PrefixState M F x n)) ↔
      Big M Q fun b => Big M L fun y => P (M.ordered b y) := by
  have hg := prefixState_map f n
  refine (big_congr l (q:=fun x => P (read M (PrefixStateGraph M F n) x))
    (fun x hx => by rw [hg.2 x hx])).trans ?_
  exact (big_pull l stage.2.1.1 hg.1 stage.2.2 d).symm.trans
    (tensor_big stage.1 l stage.2.1 d)

theorem pair_stage_test {F L W K : M.obj} (n : N M)
    (f : WitnessBank M F) (l : Ultra M (Deg M) L) (m : Martin M L)
    (w : Ultra M (Deg M) W)
    (law : Pushes M (Deg M) L (Deg M) W (read M F n.v))
    (uniform : UniformSections M W L) (k : TensorLaw M (Deg M) (Deg M) W L K) :
    ∀ {P : M.obj → Prop}, D (base M) P →
      (Big M L (fun x => P (M.ordered (Emit M F n x) (Advance M F n x))) ↔
        Big M W fun y => Big M L fun z => P (M.ordered y z)) := by
  have g := (mapSpace_spec _ _ _).mp (f.2 _ n.ok)
  obtain ⟨h,mh,e,p⟩ := pair_projects w l m g law uniform k
  intro P d
  exact (big_congr l (q:=fun x => P (read M h x)) (fun x hx => by simp only [e x hx,Advance,Emit])).trans
    ((big_pull l k.1 mh p d).symm.trans (tensor_big w l k d))

theorem successor_stage {F L W Q T Q' T' : M.obj} {n : N M}
    (f : WitnessBank M F) (l : Ultra M (Deg M) L) (m : Martin M L)
    (w : Ultra M (Deg M) W) (law : Pushes M (Deg M) L (Deg M) W (read M F n.v))
    (uniform : UniformSections M W L)
    (stage : StageLaw M F L n Q T)
    (q' : Ultra M (Arrays M (S n).v) Q') (ex : ExtendLaw M n Q W Q')
    (t' : TensorLaw M (Arrays M (S n).v) (Deg M) Q' L T') :
    StageLaw M F L (S n) Q' T' := by
  refine ⟨q',t',fun A a => ?_⟩
  let E := fun z : M.obj => M.mem z A
  let Dst := fun (b y z : M.obj) => E (M.ordered (Append M n b y) z)
  let Src := fun z => Dst (First M z) (Emit M F n (Second M z)) (Advance M F n (Second M z))
  have dE : D (base M) E := (V.root M).mem (V.const A)
  have dSrc : D (base M) Src := by
    let x := vSecond (V.root M)
    let b := vFirst (V.root M)
    let y := vEmit F (Num.const n) x
    let z := vAdvance F (Num.const n) x
    exact ((vAppend (Num.const n) b y).ord z).mem (V.const A)
  obtain ⟨K,k⟩ := tensor_exists w l
  have gs := (prefixState_map f (S n))
  rw [← t'.1.big_iff a,tensor_big q' l t' dE,push_inv_big l gs.1]
  have dd : D (base M) (fun p => Big M L fun z => E (M.ordered p z)) := by
    apply dBig
    exact ((V.root M).up.ord (V.last _)).mem (V.const A)
  refine (extended_test stage.1 w q' ex dd).trans ?_
  refine (big_congr stage.1 (fun b _ => ?_)).trans ((stage_prefix_test f l stage dSrc).symm.trans ?_)
  · have bp : D (base M) (fun v => Dst b (First M v) (Second M v)) :=
      ((vAppend (Num.const n) (V.const b) (vFirst (V.root M))).ord (vSecond (V.root M))).mem (V.const A)
    have eq := (pair_stage_test n f l m w law uniform k bp).symm
    simp only [first_ord,second_ord] at eq
    simpa only [Src,first_ord,second_ord] using eq
  · exact big_congr l fun x hx => by
      rw [gs.2 x hx]
      unfold Src PrefixState
      simp only [first_ord,second_ord, prefix_append F x n,state_succ f hx n,Outcome,Dst,E]


theorem dirac_exists {X x : M.obj} (hx : M.mem x X) :
    ∃ Q, Ultra M X Q ∧ ∀ A, M.sub A X → (M.mem A Q ↔ M.mem x A) := by
  apply makeUltra X (fun A => M.mem x A) ((V.const x).mem (V.root M)) hx (M.empty_spec _)
  · exact fun A B S a b h => h _ a b
  · intro A
    by_cases e : M.mem x A
    · exact .inl e
    · exact .inr ((diff_spec _ _ _).mpr ⟨hx,e⟩)

theorem dirac_big {X x Q : M.obj} (q : Ultra M X Q) (hx : M.mem x X)
    (law : ∀ A, M.sub A X → (M.mem A Q ↔ M.mem x A)) (P : M.obj → Prop) :
    Big M Q P ↔ P x := by
  constructor
  · rintro ⟨B,b,h⟩
    exact h _ ((law _ (q.sub b)).mp b)
  · intro h
    have e : M.sub (M.pair x x) X := fun z hz =>
      (((M.pair_spec _ _ _).mp hz).elim id id).symm ▸ hx
    exact ⟨_,(law _ e).mpr ((M.pair_spec _ _ _).mpr (.inl rfl)),
      fun z hz => (((M.pair_spec _ _ _).mp hz).elim id id).symm ▸ h⟩

theorem empty_array (M : Model.{u}) : M.mem M.empty (Arrays M (0 : N M).v) := by
  apply (arrays_spec _ _).mpr
  constructor
  · intro z
    exact ⟨fun k => (M.empty_spec _ k).elim,fun ⟨i,h,_⟩ => (M.empty_spec i h).elim⟩
  · exact fun i h => (M.empty_spec i h).elim

theorem prefix_zero (F x : M.obj) : Prefix M F x (0 : N M).v = M.empty := by
  apply M.ext
  intro z
  rw [prefix_graph F x _]
  exact ⟨fun ⟨i,h,_⟩ => (M.empty_spec i h).elim,fun h => (M.empty_spec z h).elim⟩

theorem initial_stage {F L : M.obj} (f : WitnessBank M F) (l : Ultra M (Deg M) L) :
    ∃ Q T, StageLaw M F L 0 Q T ∧
      ∀ A, M.sub A (Arrays M (0 : N M).v) → (M.mem A Q ↔ M.mem M.empty A) := by
  obtain ⟨Q,q,d⟩ := dirac_exists (empty_array M)
  obtain ⟨T,t⟩ := tensor_exists q l
  refine ⟨Q,T,⟨q,t,fun A a => ?_⟩,d⟩
  have g := prefixState_map f (0 : N M)
  rw [t.2 A a,push_inv_big l g.1]
  unfold ProductTest
  refine (dirac_big q (empty_array M) d _).trans ?_
  exact big_congr l fun x hx => by
    rw [g.2 x hx,PrefixState,prefix_zero,state_zero f hx]

def PrefixOnlyGraph (M : Model.{u}) (F : M.obj) (n : N M) :=
  InternalGraph M (Deg M) (fun x => Prefix M F x n.v)

theorem prefixOnly_map {F : M.obj} (f : WitnessBank M F) (n : N M) :
    Maps M (Deg M) (Arrays M n.v) (PrefixOnlyGraph M F n) ∧
      ∀ x, M.mem x (Deg M) → read M (PrefixOnlyGraph M F n) x = Prefix M F x n.v := by
  have h : GraphOn M (Deg M) (PrefixOnlyGraph M F n) (fun x => Prefix M F x n.v) :=
    internal_graph_spec (vPrefix F (V.root M) (V.const _))
  exact ⟨maps_of_graph h (fun _ hx => prefix_mem f hx),fun _ => at_read h⟩

theorem stage_gives_prefix_law {F L Q T : M.obj} {n : N M}
    (f : WitnessBank M F) (l : Ultra M (Deg M) L) (s : StageLaw M F L n Q T) :
    Pushes M (Deg M) L (Arrays M n.v) Q (PrefixOnlyGraph M F n) := by
  intro A a
  rw [← s.1.big_iff a,push_inv_big l (prefixOnly_map f n).1]
  have e := stage_prefix_test f l s (P:=fun z => M.mem (First M z) A)
    ((vFirst (V.root M)).mem (V.const A))
  refine (big_congr s.1 (q:=fun p => Big M L fun y => M.mem (First M (M.ordered p y)) A)
    (fun p _ => ?_)).trans (e.symm.trans ?_)
  · simp only [first_ord]
    exact ⟨fun h => l.all fun _ _ => h,fun h => by obtain ⟨_,_,k⟩ := l.witness h; exact k⟩
  · exact big_congr l fun x hx => by rw [PrefixState,first_ord,(prefixOnly_map f n).2 x hx]

end IU862.Native.Iteration
end
