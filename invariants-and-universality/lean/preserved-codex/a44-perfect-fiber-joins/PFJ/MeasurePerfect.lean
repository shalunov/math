import Mathlib.Probability.Independence.InfinitePi
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import Mathlib.Topology.MetricSpace.Perfect

/-!
# Simultaneous measure Mycielski theorem on Cantor space

A level condition is a closed positive set of *whole configurations*.
To split a level, duplicate one coordinate at a time. A positive conditional
section has positive square, so all choices of one child per parent can
simultaneously satisfy the previous condition with positive probability.
This allows direct compact fusion without any density theorem.
-/

open MeasureTheory ProbabilityTheory Function Filter Set Topology

namespace PFJ
namespace MeasurePerfect

private abbrev Tape := ℕ → Bool
private abbrev Word (n : ℕ) := Fin n → Bool
private noncomputable abbrev law (μ : Measure Tape) (I : Type) [Fintype I] :=
  Measure.pi (fun _ : I => μ)

section Duplication

variable (μ : Measure Tape) [IsProbabilityMeasure μ]
variable {I J : Type} [Fintype I] [Fintype J]

private theorem select (e : I → J) (he : Injective e) :
    MeasurePreserving (fun z : J → Tape => z ∘ e) (law μ J) (law μ I) := by
  have h : iIndepFun (fun j : J => fun z : J → Tape => z j) (law μ J) :=
    iIndepFun_pi (μ := fun _ : J => μ) (X := fun _ => id) (fun _ => aemeasurable_id)
  refine ⟨Measurable.of_eval (fun i => measurable_pi_apply (e i)), ?_⟩
  refine ((h.precomp he).map_fun_eq_pi_map
    (fun i => (measurable_pi_apply (e i)).aemeasurable)).trans ?_
  exact congrArg Measure.pi (funext fun i => (measurePreserving_eval (fun _ : J => μ) (e i)).map_eq)

private def changeAt [DecidableEq I] (i : I) (p : (I → Tape) × Tape) (j : I) : Tape :=
  if j = i then p.2 else p.1 j

private theorem resample [DecidableEq I] (i : I) :
    MeasurePreserving (changeAt i) ((law μ I).prod μ) (law μ I) := by
  let e : I → Option I := fun j => if j = i then none else some j
  have he : Injective e := by
    intro a b hab
    by_cases ha : a = i <;> by_cases hb : b = i <;> simp_all [e]
  let E := (MeasurableEquiv.piOptionEquivProd (fun _ : Option I => Tape)).symm
  have hp : MeasurePreserving E ((law μ I).prod μ) (law μ (Option I)) :=
    ⟨E.measurable, Measure.pi_map_piOptionEquivProd (fun _ : Option I => μ)⟩
  have hc : changeAt i = (fun z : Option I → Tape => z ∘ e) ∘ E := by
    funext p j
    by_cases hj : j = i <;> simp only [changeAt, comp_apply, e, hj, ite_true, ite_false] <;> rfl
  rw [hc]
  exact (select μ e he).comp hp

/-- Conditional on a common parameter, the two trials use fresh
independent coordinates. If their joint event is null, each trial is null. -/
private theorem twoTrials {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
    {S : Set (Ω × Tape)} (hs : MeasurableSet S) (hp : 0 < ν.prod μ S) :
    0 < (ν.prod μ).prod μ {p | p.1 ∈ S ∧ (p.1.1, p.2) ∈ S} := by
  by_contra! hz
  have ha : ∀ᵐ p ∂(ν.prod μ).prod μ, ¬ (p.1 ∈ S ∧ (p.1.1, p.2) ∈ S) := by
    simpa only [ae_iff, not_not] using! nonpos_iff_eq_zero.mp hz
  have hb : ∀ᵐ p ∂ν.prod μ, p ∉ S := by
    apply (Measure.ae_prod_iff_ae_ae hs.compl).mpr
    filter_upwards [Measure.ae_ae_of_ae_prod (Measure.ae_ae_of_ae_prod ha)] with z hz
    by_cases ht : ∃ x, (z, x) ∈ S ∧ ∀ᵐ y ∂μ, ¬ ((z, x) ∈ S ∧ (z, y) ∈ S)
    · obtain ⟨x, hx, hxy⟩ := ht
      exact hxy.mono fun y hy hy' => hy ⟨hx, hy'⟩
    exact hz.mono fun x hx hx' => ht ⟨x, hx', hx⟩
  exact hp.ne' (by simpa only [ae_iff, not_not] using! hb)

variable [DecidableEq I]

private def trial (t : Finset I) (S : Set (I → Tape)) : Set (Bool × I → Tape) :=
  {z | ∀ b : I → Bool, (fun i => z ((if i ∈ t then b i else false), i)) ∈ S}

private theorem trial_measurable {S : Set (I → Tape)} (hs : MeasurableSet S) (t : Finset I) :
    MeasurableSet (trial t S) := by
  unfold trial
  rw [ofPred_forall]
  exact MeasurableSet.iInter fun b =>
    (Measurable.of_eval (fun i => measurable_pi_apply ((if i ∈ t then b i else false), i))) hs

private theorem trial_pos {S : Set (I → Tape)} (hs : MeasurableSet S)
    (hp : 0 < law μ I S) (t : Finset I) : 0 < law μ (Bool × I) (trial t S) := by
  induction t using Finset.induction_on with
  | empty =>
    have he := select μ (fun i : I => (false, i)) (by
      intro i j h
      exact congrArg Prod.snd h)
    have heq : trial ∅ S = (fun z : Bool × I → Tape => z ∘ (fun i => (false, i))) ⁻¹' S := by
      ext z
      simp [trial, Function.comp_def]
    rwa [heq, he.measure_preimage hs.nullMeasurableSet]
  | @insert i t hit ih =>
    let m := law μ (Bool × I)
    let F := changeAt (false, i)
    let G := changeAt (true, i)
    have hF : MeasurePreserving F (m.prod μ) m := resample μ _
    have hG : MeasurePreserving G (m.prod μ) m := resample μ _
    have hm := trial_measurable hs t
    have hpre : 0 < m.prod μ (F ⁻¹' trial t S) := by
      rwa [hF.measure_preimage hm.nullMeasurableSet]
    have ht := twoTrials μ (hF.measurable hm) hpre
    have hd := hG.comp (hF.prod (MeasurePreserving.id μ))
    rw [← hd.measure_preimage (trial_measurable hs _).nullMeasurableSet]
    apply ht.trans_le
    apply measure_mono
    rintro ⟨⟨z,x⟩,y⟩ ⟨hx,hy⟩ b
    change (fun j => G (F (z,x),y) ((if j ∈ insert i t then b j else false),j)) ∈ S
    have eq (v : Tape) (hv : v = if b i then y else x) :
        (fun j => G (F (z,x),y) ((if j ∈ insert i t then b j else false),j)) =
        (fun j => F (z,v) ((if j ∈ t then b j else false),j)) := by
      funext j
      by_cases hji : j = i
      · subst j
        cases hb : b i <;> simp [G, F, changeAt, hit, hv, hb]
      · simp [G, F, changeAt, hji]
    cases hb : b i
    · rw [eq x (by simp [hb])]
      exact hx b
    · rw [eq y (by simp [hb])]
      exact hy b

private theorem duplicate {S : Set (I → Tape)} (hs : MeasurableSet S)
    (hp : 0 < law μ I S) :
    0 < law μ (Bool × I) {z | ∀ b : I → Bool, (fun i => z (b i, i)) ∈ S} := by
  simpa only [trial, Finset.mem_univ, ite_true] using trial_pos μ hs hp Finset.univ

end Duplication

private def pref (n : ℕ) (x : Tape) : Word n := fun i => x i.val

private def child {n : ℕ} (v : Word n) (b : Bool) : Word (n+1) :=
  Fin.snoc (α := fun _ => Bool) v b

private theorem child_pref (n : ℕ) (x : Tape) : child (pref n x) (x n) = pref (n+1) x := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · exact Fin.snoc_last _ _
  · exact Fin.snoc_castSucc _ _ j

private abbrev Tests := ∀ m : ℕ, Set (Fin m → Tape)
private def Good {I : Type} (R : Tests) (z : I → Tape) : Prop :=
  Injective z ∧ ∀ m : ℕ, 0 < m → ∀ e : Fin m → I, Injective e → z ∘ e ∈ R m

private structure Level (μ : Measure Tape) (R : Tests) (n : ℕ) where
  K : Set (Word n → Tape)
  closed : IsClosed K
  pos : 0 < law μ (Word n) K
  good : ∀ z ∈ K, Good R z
  fix : ∀ z ∈ K, ∀ z' ∈ K, ∀ i, pref n (z i) = pref n (z' i)

private def Descend {μ : Measure Tape} {R : Tests} {n : ℕ}
    (A : Level μ R n) (B : Level μ R (n+1)) : Prop :=
  ∀ z ∈ B.K, ∀ b : Word n → Bool, (fun i => z (child i (b i))) ∈ A.K

section Levels
variable (μ : Measure Tape) [IsProbabilityMeasure μ] [NullSingletonClass μ]
variable (R : Tests) (hfull : ∀ m, 0 < m → ∀ᵐ z ∂law μ (Fin m), z ∈ R m)
variable {I : Type} [Fintype I]

private theorem ae_injective : ∀ᵐ z ∂law μ I, Injective z := by
  classical
  have h : ∀ᵐ z ∂law μ I, ∀ i j, i ≠ j → z i ≠ z j := by
    refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
    by_cases he : i = j
    · exact Eventually.of_forall fun _ h => False.elim (h he)
    have hme : MeasurableSet {z : I → Tape | z i ≠ z j} :=
      (measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply j)).compl
    have ht := resample (I := I) μ i
    suffices ∀ᵐ z ∂law μ I, z i ≠ z j from this.mono fun _ h _ => h
    rw [← ht.map_eq, ae_map_iff ht.measurable.aemeasurable hme]
    apply (Measure.ae_prod_iff_ae_ae (ht.measurable hme)).mpr
    exact Eventually.of_forall fun z => (μ.ae_ne (z j)).mono fun x hx => by
      simpa [changeAt, Ne.symm he] using hx
  exact h.mono fun _ hz i j hij => by_contra fun hne => hz i j hne hij

include hfull in
private theorem ae_good : ∀ᵐ z ∂law μ I, Good R z := by
  have h : ∀ᵐ z ∂law μ I, ∀ m : ℕ, 0 < m → ∀ e : Fin m → I, Injective e → z ∘ e ∈ R m := by
    refine ae_all_iff.mpr fun m => ae_all_iff.mpr fun hm =>
      ae_all_iff.mpr fun e => ae_all_iff.mpr fun he => ?_
    exact (select μ _ he).quasiMeasurePreserving.ae (hfull m hm)
  exact (ae_injective μ).and h

include hfull in
private theorem refineLevel {n : ℕ} {S : Set (Word n → Tape)}
    (hs : MeasurableSet S) (hp : 0 < law μ (Word n) S) :
    ∃ A : Level μ R n, A.K ⊆ S := by
  obtain ⟨T, hT, hm, hn⟩ := exists_measurable_superset_of_null
    (ae_iff.mp (ae_good (I := Word n) μ R hfull))
  let U := S ∩ Tᶜ
  have hU : 0 < law μ (Word n) U := by
    rwa [show U = S ∩ Tᶜ from rfl, measure_inter_conull (by rwa [compl_compl])]
  let code : (Word n → Tape) → Word n → Word n := fun z i => pref n (z i)
  have hc : Measurable code :=
    Measurable.of_eval fun i => Measurable.of_eval fun j =>
      (measurable_pi_apply j.val).comp (measurable_pi_apply i)
  let V := fun c => U ∩ code ⁻¹' {c}
  have hV : (⋃ c, V c) = U := by
    ext z
    exact ⟨fun h => by obtain ⟨_, h', -⟩ := mem_iUnion.mp h; exact h',
      fun h => mem_iUnion.mpr ⟨code z, h, rfl⟩⟩
  obtain ⟨c, hpos⟩ := exists_measure_pos_of_not_measure_iUnion_null
    (show law μ (Word n) (⋃ c, V c) ≠ 0 by rwa [hV, ← pos_iff_ne_zero])
  have hmV : MeasurableSet (V c) := (hs.inter hm.compl).inter (hc (measurableSet_singleton c))
  obtain ⟨K, hK, hcl, hk⟩ := hmV.exists_lt_isClosed_of_ne_top (measure_ne_top _ _) hpos
  refine ⟨⟨K, hcl, hk, ?_, ?_⟩, fun _ hz => (hK hz).1.1⟩
  · exact fun _ hz => Classical.byContradiction fun h => (hK hz).1.2 (hT h)
  · intro z hz z' hz' i
    have he : code z = c := (hK hz).2
    have he' : code z' = c := (hK hz').2
    exact congrFun (he.trans he'.symm) i

include hfull in
private theorem nextLevel {n : ℕ} (A : Level μ R n) :
    ∃ B : Level μ R (n+1), Descend A B := by
  let e : Bool × Word n ≃ Word (n+1) := Fin.snocEquiv (fun _ => Bool)
  have he := select μ e e.injective
  let W := {z : Bool × Word n → Tape | ∀ b : Word n → Bool, (fun i => z (b i, i)) ∈ A.K}
  have hW : MeasurableSet W := by
    unfold W
    rw [ofPred_forall]
    exact MeasurableSet.iInter fun b =>
      (Measurable.of_eval fun i => measurable_pi_apply (b i, i)) A.closed.measurableSet
  obtain ⟨B, hB⟩ := refineLevel μ R hfull (n := n+1) (he.measurable hW)
    (by rw [he.measure_preimage hW.nullMeasurableSet]; exact duplicate μ A.closed.measurableSet A.pos)
  exact ⟨B, fun _ hz => hB hz⟩

include hfull in
private theorem levels : ∃ A : ∀ n, Level μ R n, ∀ n, Descend (A n) (A (n+1)) := by
  obtain ⟨A₀, -⟩ := refineLevel μ R hfull (n := 0) MeasurableSet.univ (by simp)
  choose step hstep using fun n (A : Level μ R n) => nextLevel μ R hfull A
  exact ⟨Nat.rec A₀ step, fun n => hstep n _⟩

end Levels

section Fusion

variable {μ : Measure Tape} {R : Tests} {n : ℕ}

/-- Arbitrary maps on Cantor space, with the topology of pointwise convergence.
Every section through the input cylinders must give an allowed configuration. -/
private def maps (A : Level μ R n) : Set (Tape → Tape) :=
  {p | ∀ s : Word n → Tape, (∀ i, pref n (s i) = i) → p ∘ s ∈ A.K}

private theorem closed_maps (A : Level μ R n) : IsClosed (maps A) := by
  unfold maps
  simp only [ofPred_forall]
  exact isClosed_iInter fun s => isClosed_iInter fun _ =>
    A.closed.preimage (continuous_pi fun i => continuous_apply (s i))

private theorem level_nonempty (A : Level μ R n) : A.K.Nonempty := by
  by_contra! he
  exact A.pos.ne' (by rw [he, measure_empty])

private theorem nonempty_maps (A : Level μ R n) : (maps A).Nonempty := by
  obtain ⟨z, hz⟩ := level_nonempty A
  refine ⟨z ∘ pref n, fun s hs => ?_⟩
  rwa [show (z ∘ pref n) ∘ s = z from funext fun i => congrArg z (hs i)]

private def pad {n : ℕ} (v : Word n) : Tape := fun i => if h : i < n then v ⟨i, h⟩ else false

private theorem pref_pad (v : Word n) : pref n (pad v) = v := by
  funext i
  simp [pref, pad]

/-- Extend any partial section indexed by an injective family of prefixes. -/
private theorem sectionThrough {I : Type} (f : I → Tape) (hf : Injective (pref n ∘ f)) :
    ∃ s : Word n → Tape, (∀ i, pref n (s i) = i) ∧ ∀ a, s (pref n (f a)) = f a := by
  classical
  refine ⟨extend (pref n ∘ f) f pad, ?_, hf.extend_apply _ _⟩
  intro i
  by_cases he : ∃ a, (pref n ∘ f) a = i
  · obtain ⟨a, rfl⟩ := he
    rw [hf.extend_apply]
    rfl
  · rw [extend_apply' _ _ _ he, pref_pad]

private theorem maps_mono {A : Level μ R n} {B : Level μ R (n+1)}
    (h : Descend A B) : maps B ⊆ maps A := by
  intro p hp s hs
  let b : Word n → Bool := fun i => s i n
  have he : Injective (pref (n+1) ∘ s) := by
    intro i j hij
    have ht : pref n (s i) = pref n (s j) :=
      funext fun k => congrFun hij k.castSucc
    exact (hs i).symm.trans (ht.trans (hs j))
  obtain ⟨t, ht, hts⟩ := sectionThrough s he
  have hx := h _ (hp t ht) b
  convert hx using 1
  funext i
  change p (s i) = p (t (child i (s i n)))
  have heq : child i (s i n) = pref (n+1) (s i) := by
    simpa only [hs i] using child_pref n (s i)
  rw [heq, hts]

private theorem compactFusion (A : ∀ n, Level μ R n) (h : ∀ n, Descend (A n) (A (n+1))) :
    ∃ p : Tape → Tape, ∀ n, p ∈ maps (A n) := by
  obtain ⟨p, hp⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun n => maps (A n)) (fun n => maps_mono (h n)) (fun n => nonempty_maps _)
    (closed_maps _).isCompact (fun _ => closed_maps _)
  exact ⟨p, mem_iInter.mp hp⟩

private theorem eventually_injective {I : Type} [Finite I] {f : I → Tape} (hf : Injective f) :
    ∀ᶠ n in atTop, Injective (pref n ∘ f) := by
  have h : ∀ᶠ n in atTop, ∀ i j, pref n (f i) = pref n (f j) → i = j := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases he : i = j
    · exact Eventually.of_forall fun _ _ => he
    obtain ⟨k, hk⟩ := Function.ne_iff.mp (hf.ne he)
    filter_upwards [eventually_gt_atTop k] with n hn hEq
    exact False.elim (hk (congrFun hEq ⟨k, hn⟩))
  exact h.mono fun _ hn i j => hn i j

variable {A : ∀ n, Level μ R n} {p : Tape → Tape} (hp : ∀ n, p ∈ maps (A n))

include hp in
private theorem realized {I : Type} [Finite I] {f : I → Tape} (hf : Injective f) :
    ∃ n, ∃ e : I → Word n, Injective e ∧ ∃ z ∈ (A n).K, p ∘ f = z ∘ e := by
  obtain ⟨n, hn⟩ := (eventually_injective hf).exists
  obtain ⟨s, hs, hsf⟩ := sectionThrough f hn
  exact ⟨n, pref n ∘ f, hn, p ∘ s, hp n s hs, funext fun i => congrArg p (hsf i).symm⟩

include hp in
private theorem inj : Injective p := by
  intro x y h
  by_contra hne
  let f : Bool → Tape := fun b => if b then y else x
  have hf : Injective f := by
    intro a b hab
    cases a <;> cases b <;> simp_all [f, Ne.symm hne]
  obtain ⟨n, e, he, z, hz, hEq⟩ := realized hp hf
  have hpf : Injective (p ∘ f) := by rw [hEq]; exact ((A n).good z hz).1.comp he
  exact Bool.false_ne_true (hpf (a₁ := false) (a₂ := true) h)

include hp in
private theorem cont : Continuous p := by
  apply continuous_pi
  intro k
  obtain ⟨z, hz⟩ := level_nonempty (A (k+1))
  have he : (fun x => p x k) = (fun i => z i k) ∘ pref (k+1) := by
    funext x
    obtain ⟨s, hs, hsx⟩ := sectionThrough (n := k+1) (fun _ : Unit => x)
      (fun _ _ _ => Subsingleton.elim _ _)
    have h := (A (k+1)).fix _ (hp _ s hs) z hz (pref (k+1) x)
    have h' : p (s (pref (k+1) x)) k = z (pref (k+1) x) k := congrFun h (Fin.last k)
    rw [hsx ()] at h'
    exact h'
  rw [he]
  exact continuous_of_discreteTopology.comp (continuous_pi fun i => continuous_apply i.val)

include hp in
private theorem tests (m : ℕ) (hm : 0 < m) (z : Fin m → Tape) (hz : Injective z)
    (hzp : range z ⊆ range p) : z ∈ R m := by
  choose f hf using fun i => hzp (mem_range_self (f := z) i)
  have he : p ∘ f = z := funext hf
  have hi : Injective f := fun i j h => hz (by rw [← he]; exact congrArg p h)
  obtain ⟨n, e, hi', w, hw, hEq⟩ := realized hp hi
  rw [← he, hEq]
  exact ((A n).good w hw).2 m hm e hi'

end Fusion

private theorem perfectImage {p : Tape → Tape} (hp : Continuous p) (hi : Injective p) :
    Perfect (range p) := by
  refine ⟨(isCompact_range hp).isClosed, preperfect_iff_nhds.mpr ?_⟩
  rintro _ ⟨a, rfl⟩ U hU
  let x (n : ℕ) : Tape := fun k => if k = n then !(a k) else a k
  have hx : Tendsto x atTop (𝓝 a) := by
    apply tendsto_pi_nhds.mpr
    intro k
    refine tendsto_const_nhds.congr' ((eventually_ge_atTop (k+1)).mono fun n hn => ?_)
    simp [x, show k ≠ n by omega]
  obtain ⟨n, hn⟩ := ((hp.continuousAt.tendsto.comp hx).eventually hU).exists
  refine ⟨p (x n), ⟨hn, mem_range_self _⟩, fun h => ?_⟩
  have H := congrFun (hi h) n
  cases he : a n <;> simp [x, he] at H

end MeasurePerfect
open MeasurePerfect

/-- Simultaneous measure Mycielski on Cantor space. The hypothesis is on
ordered tuples sampled independently and the conclusion holds for *all*
ordered tuples of distinct points. Tests of the same arity may be
intersected countably many times by `ae_all_iff`. -/
theorem measurePerfect (μ : Measure (ℕ → Bool)) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (R : ∀ m : ℕ, Set (Fin m → ℕ → Bool))
    (hfull : ∀ m, 0 < m → ∀ᵐ z ∂Measure.pi (fun _ : Fin m => μ), z ∈ R m) :
    ∃ P : Set (ℕ → Bool), P.Nonempty ∧ Perfect P ∧
      ∀ m : ℕ, 0 < m → ∀ z : Fin m → ℕ → Bool, Injective z → range z ⊆ P → z ∈ R m := by
  obtain ⟨A, hA⟩ := levels μ R hfull
  obtain ⟨p, hp⟩ := compactFusion A hA
  exact ⟨range p, range_nonempty _, perfectImage (cont hp) (inj hp), tests hp⟩

/-- Jointly sample a label field and independently sampled addresses.
For almost every fixed field, one perfect family in the branch image
meets the tests at every positive arity. No slice hypothesis with fixed
addresses is needed. -/
theorem measurePerfectFamily {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    (μ : Measure (ℕ → Bool)) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (X : Ω → (ℕ → Bool) → (ℕ → Bool)) (hX : ∀ w, Continuous (X w)) (hi : ∀ w, Injective (X w))
    (R : ∀ m : ℕ, Set (Fin m → ℕ → Bool))
    (hfull : ∀ m, 0 < m → ∀ᵐ t ∂ν.prod (Measure.pi (fun _ : Fin m => μ)), X t.1 ∘ t.2 ∈ R m) :
    ∀ᵐ w ∂ν, ∃ P ⊆ range (X w), P.Nonempty ∧ Perfect P ∧
      ∀ m : ℕ, 0 < m → ∀ z : Fin m → ℕ → Bool, Injective z → range z ⊆ P → z ∈ R m := by
  have hw : ∀ᵐ w ∂ν, ∀ m : ℕ, 0 < m → ∀ᵐ t ∂law μ (Fin m), X w ∘ t ∈ R m :=
    ae_all_iff.mpr fun m => ae_all_iff.mpr fun hm => Measure.ae_ae_of_ae_prod (hfull m hm)
  filter_upwards [hw] with w h
  let T : Tests := fun m => {z | X w ∘ z ∈ R m}
  obtain ⟨A, hA⟩ := levels μ T h
  obtain ⟨p, hp⟩ := compactFusion A hA
  refine ⟨range (X w ∘ p), range_comp_subset_range _ _, range_nonempty _,
    perfectImage ((hX w).comp (cont hp)) ((hi w).comp (inj hp)), ?_⟩
  intro m hm z hz hzP
  choose f hf using fun i => hzP (mem_range_self (f := z) i)
  have he : (X w ∘ p) ∘ f = z := funext hf
  have hpf : Injective (p ∘ f) := fun i j heq => hz (by rw [← he]; exact congrArg (X w) heq)
  rw [← he]
  exact tests hp m hm (p ∘ f) hpf (range_comp_subset_range _ _)

/-- The countable version of the simultaneous measure Mycielski lemma,
allowing arities to repeat in an arbitrary countable family. -/
theorem measurePerfectCountable {I : Type*} [Countable I]
    (μ : Measure (ℕ → Bool)) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (arity : I → ℕ) (ha : ∀ i, 0 < arity i)
    (R : ∀ i : I, Set (Fin (arity i) → ℕ → Bool))
    (hfull : ∀ i, ∀ᵐ z ∂Measure.pi (fun _ : Fin (arity i) => μ), z ∈ R i) :
    ∃ P : Set (ℕ → Bool), P.Nonempty ∧ Perfect P ∧
      ∀ i : I, ∀ z : Fin (arity i) → ℕ → Bool, Injective z → range z ⊆ P → z ∈ R i := by
  let T : Tests := fun m => {z | ∀ i, ∀ e : m = arity i, z ∘ Fin.cast e.symm ∈ R i}
  have ht (m : ℕ) (_ : 0 < m) : ∀ᵐ z ∂law μ (Fin m), z ∈ T m := by
    refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun e => ?_
    subst m
    exact hfull i
  obtain ⟨P, hn, hp, hP⟩ := measurePerfect μ T ht
  exact ⟨P, hn, hp, fun i z hz h => hP (arity i) (ha i) z hz h i rfl⟩

end PFJ
