import IU862NativeIterationLaw

/-! All the internally finite initial marginals, including nonstandard
model naturals; no inference of a countable law from these marginals. -/
open IU16410 IU823FO IU882 Classical
noncomputable section
namespace IU862.Native.Iteration
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3000000
set_option maxRecDepth 4500

variable {Γ : Type u} {A : Ctx M Γ}

theorem dSub {x y : Γ → M.obj} (vx : V A x) (vy : V A y) :
    D A (fun t => M.sub (x t) (y t)) := by
  apply D.all
  exact ((V.last A).mem vx.up).imp ((V.last A).mem vy.up)

theorem dMapsVar {x y g : Γ → M.obj} (dx : V A x) (dy : V A y) (dg : V A g) :
    D A (fun t => Maps M (x t) (y t) (g t)) := by
  unfold Maps GraphOn
  apply D.and
  · apply D.all
    apply D.iff ((V.last A).mem dg.up)
    apply D.ex
    exact ((V.last _).mem dx.up.up).and
      ((V.last A).up.eq ((V.last _).ord (dg.up.up.rd (V.last _))))
  · apply D.all
    exact ((V.last A).mem dx.up).imp ((dg.up.rd (V.last A)).mem dy.up)

theorem vArrays {I : Γ → M.obj} (vi : V A I) : V A (fun t => Arrays M (I t)) := by
  apply V.spec (r:=fun t a => ∀ g, M.mem g a ↔ Maps M (I t) (Deg M) g)
  · apply D.all
    exact ((V.last _).mem (V.last A).up).iff (dMapsVar vi.up.up (V.const _) (V.last _))
  · exact fun t a => ⟨fun h => M.ext _ _ fun z => (h z).trans (arrays_spec _ _).symm,
      by rintro rfl; exact fun _ => arrays_spec _ _⟩

theorem vProdObj {x y : Γ → M.obj} (dx : V A x) (dy : V A y) :
    V A (fun t => ProdObj M (x t) (y t)) := by
  apply V.spec (r:=fun t a => ∀ z, M.mem z a ↔ ∃ u v,
    M.mem u (x t) ∧ M.mem v (y t) ∧ z = M.ordered u v)
  · apply D.all
    apply D.iff ((V.last _).mem (V.last A).up)
    apply D.ex
    apply D.ex
    let u := (V.last A.up.up).up
    let v := V.last A.up.up.up
    exact (u.mem dx.up.up.up.up).and ((v.mem dy.up.up.up.up).and
      ((V.last A.up).up.up.eq (u.ord v)))
  · exact fun t a => ⟨fun h => M.ext _ _ fun z => (h z).trans (prodObj_spec _ _ _).symm,
      by rintro rfl; exact fun _ => prodObj_spec _ _ _⟩

theorem dBigVar {U : Γ → M.obj} (vu : V A U) {p : Γ → M.obj → Prop}
    (dp : D A.up (fun a => p a.1 a.2)) : D A (fun a => Big M (U a) (p a)) := by
  unfold Big
  apply D.ex
  apply D.and ((V.last _).mem vu.up)
  apply D.all
  apply D.imp ((V.last _).mem (V.last _).up)
  apply D.pull (r:=fun a : (Γ × M.obj) × M.obj => (a.1.1,a.2)) dp
  intro t ht
  rcases ht with rfl|⟨x,hx,rfl⟩
  · exact .inl rfl
  · exact .inr ⟨_,.inr ⟨x,hx,rfl⟩,rfl⟩

def Marginal (M : Model.{u}) (F L : M.obj) (n : N M) :=
  collect M fun A => M.sub A (Arrays M n.v) ∧
    Big M L (fun x => M.mem (Prefix M F x n.v) A)

theorem dMarginalTest (F L : M.obj) {n : Γ → N M} {a : Γ → M.obj}
    (dn : Num A n) (da : V A a) :
    D A (fun t => M.sub (a t) (Arrays M (n t).v) ∧
      Big M L (fun x => M.mem (Prefix M F x (n t).v) (a t))) :=
  (dSub da (vArrays dn.v)).and
    (dBig L ((vPrefix F (V.last A) dn.up.v).mem da.up))

theorem marginal_spec (F L : M.obj) (n : N M) (a : M.obj) :
    M.mem a (Marginal M F L n) ↔
      M.sub a (Arrays M n.v) ∧ Big M L (fun x => M.mem (Prefix M F x n.v) a) := by
  apply collect_spec
  obtain ⟨g,h⟩ := sep (M.power (Arrays M n.v))
    (dMarginalTest F L (Num.const n) (V.root M))
  refine ⟨g,fun z => (h z).trans ⟨And.right,fun q => ⟨(M.power_spec _ _).mpr q.1,q⟩⟩⟩

theorem vMarginal (F L : M.obj) {n : Γ → N M} (dn : Num A n) :
    V A (fun t => Marginal M F L (n t)) := by
  apply V.spec (r:=fun t b => ∀ a, M.mem a b ↔ M.sub a (Arrays M (n t).v) ∧
    Big M L (fun x => M.mem (Prefix M F x (n t).v) a))
  · apply D.all
    exact ((V.last _).mem (V.last A).up).iff (dMarginalTest F L dn.up.up (V.last _))
  · exact fun t b => ⟨fun h => M.ext _ _ fun z => (h z).trans (marginal_spec F L _ _).symm,
      by rintro rfl; exact fun _ => marginal_spec F L _ _⟩

theorem marginal_canonical {F L Q : M.obj} {n : N M}
    (f : WitnessBank M F) (l : Ultra M (Deg M) L) (q : Ultra M (Arrays M n.v) Q)
    (p : Pushes M (Deg M) L (Arrays M n.v) Q (PrefixOnlyGraph M F n)) :
    Q = Marginal M F L n := by
  apply M.ext
  intro A
  rw [marginal_spec]
  have g := prefixOnly_map f n
  have b (h : M.sub A (Arrays M n.v)) : M.mem A Q ↔ Big M L (fun x => M.mem (Prefix M F x n.v) A) :=
    (p A h).trans ((push_inv_big l g.1).trans (big_congr l fun x hx => by rw [g.2 x hx]))
  exact ⟨fun h => ⟨q.sub h,(b (q.sub h)).mp h⟩,fun ⟨h,k⟩ => (b h).mpr k⟩

theorem marginal_is_ultra {F L : M.obj} (f : WitnessBank M F) (l : Ultra M (Deg M) L)
    (n : N M) :
    Ultra M (Arrays M n.v) (Marginal M F L n) ∧
      Pushes M (Deg M) L (Arrays M n.v) (Marginal M F L n) (PrefixOnlyGraph M F n) := by
  obtain ⟨Q,q,p⟩ := push_along l (prefixOnly_map f n).1
  have e := marginal_canonical f l q p
  exact e ▸ ⟨q,p⟩

def StageFormula (M : Model.{u}) (F L : M.obj) (n : N M) :=
  ∀ A, M.sub A (ProdObj M (Arrays M n.v) (Deg M)) →
    (Big M (Marginal M F L n) (fun b => Big M L (fun y => M.mem (M.ordered b y) A)) ↔
      Big M L (fun x => M.mem (PrefixState M F x n) A))

theorem dStageFormula (F L : M.obj) {n : Γ → N M} (dn : Num A n) :
    D A (fun t => StageFormula M F L (n t)) := by
  unfold StageFormula
  apply D.all
  let E := V.last A
  apply D.imp (dSub E (vProdObj (vArrays dn.up.v) (V.const _)))
  apply D.iff
  · apply dBigVar (vMarginal F L dn.up)
    apply dBig
    exact (((V.last A.up).up.ord (V.last _)).mem E.up.up)
  · apply dBig
    exact (vPrefixState F (V.last A.up) dn.up.up).mem E.up

theorem stage_formula_of_stage {F L Q T : M.obj} {n : N M}
    (f : WitnessBank M F) (l : Ultra M (Deg M) L) (stage : StageLaw M F L n Q T) :
    StageFormula M F L n := by
  have qu := marginal_canonical f l stage.1 (stage_gives_prefix_law f l stage)
  intro A _
  rw [← qu]
  exact (stage_prefix_test f l stage ((V.root M).mem (V.const A))).symm

theorem has_stage_of_formula {F L : M.obj} (f : WitnessBank M F) (l : Ultra M (Deg M) L)
    {n : N M} (p : StageFormula M F L n) :
    ∃ T, StageLaw M F L n (Marginal M F L n) T := by
  have q := (marginal_is_ultra f l n).1
  obtain ⟨T,t⟩ := tensor_exists q l
  refine ⟨T,q,t,fun A a => ?_⟩
  have g := prefixState_map f n
  rw [t.2 A a,push_inv_big l g.1]
  exact (p A a).trans (big_congr l fun x hx => by rw [g.2 x hx])

def FactorBank (M : Model.{u}) (F L B : M.obj) :=
  Maps M M.omega (M.power (M.power (Deg M))) B ∧
  ∀ n : N M, Ultra M (Deg M) (read M B n.v) ∧
    Pushes M (Deg M) L (Deg M) (read M B n.v) (read M F n.v) ∧
    UniformSections M (read M B n.v) L

/-- All finite stages of the internally coded run have the actual ordered
initial law times Martin, assuming only the same-model per-factor
uniformization needed for the checked binary absorption. -/
theorem every_internal_stage {F L B : M.obj} (f : WitnessBank M F)
    (l : Ultra M (Deg M) L) (m : Martin M L) (law : FactorBank M F L B) (n : N M) :
    ∃ T, StageLaw M F L n (Marginal M F L n) T := by
  apply has_stage_of_formula f l
  apply D.ind (r:=StageFormula M F L) (dStageFormula F L (Num.norm (V.root M))) _ _ n
  · obtain ⟨_,_,s,_⟩ := initial_stage f l
    exact stage_formula_of_stage f l s
  · intro i h
    obtain ⟨T,s⟩ := has_stage_of_formula f l h
    obtain ⟨w,p,u⟩ := law.2 i
    obtain ⟨Q',q',e⟩ := extend_law_exists i s.1 w
    obtain ⟨T',t'⟩ := tensor_exists q' l
    exact stage_formula_of_stage f l (successor_stage f l m w p u s q' e t')

/-- The canonical marginals are based at the empty array and satisfy the
literal ordered-product append law at every internal index. -/
theorem actual_finite_marginals {F L B : M.obj} (f : WitnessBank M F)
    (l : Ultra M (Deg M) L) (m : Martin M L) (law : FactorBank M F L B) :
    (∀ A, M.sub A (Arrays M (0 : N M).v) → (M.mem A (Marginal M F L 0) ↔ M.mem M.empty A)) ∧
    (∀ n : N M, ExtendLaw M n (Marginal M F L n) (read M B n.v) (Marginal M F L (S n))) ∧
    ∀ n : N M, Pushes M (Deg M) L (Arrays M n.v) (Marginal M F L n) (PrefixOnlyGraph M F n) := by
  refine ⟨?_,?_,fun n => (marginal_is_ultra f l n).2⟩
  · obtain ⟨Q,T,s,h⟩ := initial_stage f l
    rwa [← marginal_canonical f l s.1 (stage_gives_prefix_law f l s)]
  · intro n
    obtain ⟨T,s⟩ := every_internal_stage f l m law n
    obtain ⟨w,p,u⟩ := law.2 n
    obtain ⟨Q',q',e⟩ := extend_law_exists n s.1 w
    obtain ⟨T',t'⟩ := tensor_exists q' l
    have a := successor_stage f l m w p u s q' e t'
    have eq := marginal_canonical f l a.1 (stage_gives_prefix_law f l a)
    exact eq ▸ e


def Restrict (M : Model.{u}) (I p : M.obj) :=
  InternalGraph M I (read M p)

theorem restrict_graph (I p : M.obj) :
    GraphOn M I (Restrict M I p) (read M p) :=
  internal_graph_spec ((V.const p).rd (V.root M))

theorem vRestrict {I p : Γ → M.obj} (di : V A I) (dp : V A p) :
    V A (fun t => Restrict M (I t) (p t)) := by
  apply V.spec (r:=fun t g => GraphOn M (I t) g (read M (p t)))
  · unfold GraphOn
    apply D.all; apply D.iff ((V.last _).mem (V.last A).up)
    apply D.ex
    exact ((V.last _).mem di.up.up.up).and
      ((V.last A.up).up.eq ((V.last _).ord (dp.up.up.up.rd (V.last _))))
  · exact fun t g => ⟨fun h => M.ext _ _ fun z => (h z).trans (restrict_graph _ _ z).symm,
      by rintro rfl; exact restrict_graph _ _⟩

theorem nat_sub_of_le {i j : N M} (h : i ≤ j) : M.sub i.v j.v :=
  fun x hx => tll (a:=⟨x,nat_sub_omega i _ hx⟩) (b:=i) hx h

theorem restrict_prefix_object (F x : M.obj) {I J : M.obj} (hi : M.sub I J) :
    Restrict M I (Prefix M F x J) = Prefix M F x I := by
  apply M.ext
  intro z
  rw [restrict_graph,prefix_graph]
  exact exists_congr fun i => and_congr_right fun h => by
    rw [at_read (prefix_graph F x J) (hi i h)]

def PrefixRestriction (M : Model.{u}) (I J : M.obj) :=
  InternalGraph M (Arrays M J) (Restrict M I)

theorem prefixRestriction_map {I J : M.obj} (hi : M.sub I J) :
    Maps M (Arrays M J) (Arrays M I) (PrefixRestriction M I J) ∧
      ∀ p, M.mem p (Arrays M J) → read M (PrefixRestriction M I J) p = Restrict M I p := by
  have g : GraphOn M (Arrays M J) (PrefixRestriction M I J) (Restrict M I) :=
    internal_graph_spec (vRestrict (V.const _) (V.root M))
  refine ⟨maps_of_graph g ?_,fun _ => at_read g⟩
  intro p hp
  exact (arrays_spec _ _).mpr (maps_of_graph (restrict_graph I p)
    (fun i h => ((arrays_spec _ _).mp hp).2 _ (hi _ h)))

/-- Finite marginals cohere as laws, with the actual graph restriction
between the two varying internal initial carriers. -/
theorem marginal_restriction {F L : M.obj} (f : WitnessBank M F) (l : Ultra M (Deg M) L)
    {i j : N M} (h : i ≤ j) :
    Pushes M (Arrays M j.v) (Marginal M F L j) (Arrays M i.v) (Marginal M F L i)
      (PrefixRestriction M i.v j.v) := by
  intro A a
  have hj := (marginal_is_ultra f l j)
  have res := prefixRestriction_map (nat_sub_of_le h)
  rw [push_inv_big hj.1 res.1]
  have dp : D (base M) (fun x => M.mem (read M (PrefixRestriction M i.v j.v) x) A) :=
    ((V.const _).rd (V.root M)).mem (V.const _)
  rw [big_pull l hj.1 (prefixOnly_map f j).1 hj.2 dp,marginal_spec,and_iff_right a]
  apply big_congr l
  intro x hx
  rw [(prefixOnly_map f j).2 x hx,res.2 _ (prefix_mem f hx),restrict_prefix_object F x (nat_sub_of_le h)]

def MarginalBank (M : Model.{u}) (F L : M.obj) :=
  InternalGraph M M.omega (fun i => Marginal M F L (asN M i))

theorem marginal_bank_graph (F L : M.obj) :
    GraphOn M M.omega (MarginalBank M F L) (fun i => Marginal M F L (asN M i)) :=
  internal_graph_spec (vMarginal F L (Num.norm (V.root M)))


def FullOutcomeGraph (M : Model.{u}) (F : M.obj) :=
  InternalGraph M (Deg M) (fun x => Prefix M F x M.omega)

theorem full_outcome_map {F : M.obj} (f : WitnessBank M F) :
    Maps M (Deg M) (Arrays M M.omega) (FullOutcomeGraph M F) ∧
      ∀ x, M.mem x (Deg M) → read M (FullOutcomeGraph M F) x = Prefix M F x M.omega := by
  have g : GraphOn M (Deg M) (FullOutcomeGraph M F) (fun x => Prefix M F x M.omega) :=
    internal_graph_spec (vPrefix F (V.root M) (V.const _))
  exact ⟨maps_of_graph g (fun _ hx => prefix_mem f hx),fun _ => at_read g⟩

/-- A real countable law exists as a pushforward from Martin, with exact
initial marginals. It is not hereby identified with the independently
sampled representative law; that is a separate uniqueness theorem. -/
theorem actual_countable_pushforward {F L : M.obj} (f : WitnessBank M F) (l : Ultra M (Deg M) L) :
    ∃ U, Ultra M (Arrays M M.omega) U ∧
      Pushes M (Deg M) L (Arrays M M.omega) U (FullOutcomeGraph M F) ∧
      ∀ n : N M, Pushes M (Arrays M M.omega) U (Arrays M n.v)
        (Marginal M F L n) (PrefixRestriction M n.v M.omega) := by
  have g := full_outcome_map f
  obtain ⟨U,u,e⟩ := push_along l g.1
  refine ⟨U,u,e,fun n A a => ?_⟩
  have h := nat_sub_omega n
  have r := prefixRestriction_map h
  rw [push_inv_big u r.1]
  have dd : D (base M) (fun p => M.mem (read M (PrefixRestriction M n.v M.omega) p) A) :=
    ((V.const _).rd (V.root M)).mem (V.const _)
  rw [big_pull l u g.1 e dd,marginal_spec,and_iff_right a]
  apply big_congr l
  intro x hx
  rw [g.2 x hx,r.2 _ (prefix_mem f hx),restrict_prefix_object F x h]

end IU862.Native.Iteration
end
