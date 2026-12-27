import GuestFields1796

/-! A common indexing of a dense family which includes all the marked generators.
A successful two-sided test on the larger family restricts to the smaller one. -/
noncomputable section
namespace FixedCardinal.SectionHost
open Cardinal IU1631 InvariantsUniversality.ModelHistory
universe u

variable {Γ : Type u}

theorem restricted (V : Guest Γ) (U : Field.{u}) (e : Γ → Label.{u})
    (h : ∀ r w, U.cut r (w.map e) = V.cut r w) (G : Host C.{u} K) :
    receivesValue U G ≤ receivesValue V G := by
  refine iSup_le fun f => le_iSup_of_le (f ∘ e) (inf_le_inf ?_ ?_)
  · refine le_iInf fun i => (iInf_le _ i).trans (iSup_mono fun r => le_iInf fun w => ?_)
    simpa only [h,List.map_map] using (iInf_le
      (fun a : List Label.{u} => U.cut r a ⇨ G.test i (a.map f)) (w.map e))
  · refine le_iInf fun r => (iInf_le _ r).trans (iSup_mono fun i => le_iInf fun w => ?_)
    simpa only [h,List.map_map] using (iInf_le
      (fun a : List Label.{u} => G.test i (a.map f) ⇨ U.cut r a) (w.map e))

theorem extendDense (V : Guest Γ) (hV : Small V) (hc : #Γ ≤ fixedTheta) :
    ∃ U : Field.{u}, Listed U ∧
      (∀ G, receivesValue U G ≤ receivesValue V G) ∧
      (∀ q, Primes q V → Primes q U) ∧
      (∀ p, RealSpaces p V → RealSpaces p U) := by
  have hl : #Label.{u} = K.{u} := mk_ord_toType _
  have hsum : #(Γ ⊕ Label.{u}) ≤ #Label.{u} := by
    rw [mk_sum,lift_id,lift_id,hl]
    exact (add_le_add_left (hc.trans theta_lt.le) _).trans_eq (Cardinal.add_eq_self
      fixedK_uncountable.le)
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp hsum
  have dense (z : Point.{u}) : ∃ w : Label.{u} → V.E z,
      DenseRange w ∧ ∀ g, w (e (.inl g)) = V.v z g := by
    obtain ⟨s,ds,cs⟩ := hV z
    obtain ⟨j⟩ := (Cardinal.le_def _ _).mp (cs.trans (theta_lt.le.trans_eq hl.symm))
    let d : Label.{u} → V.E z := Function.extend j Subtype.val (fun _ => 0)
    let w := Function.extend e (Sum.elim (V.v z) d) (fun _ => 0)
    refine ⟨w,ds.mono ?_,fun g => e.injective.extend_apply _ _ _⟩
    intro x hx
    refine ⟨e (.inr (j ⟨x,hx⟩)),?_⟩
    simp only [w,e.injective.extend_apply, Sum.elim_inr,d,j.injective.extend_apply]
  choose w dw mem using dense
  let U : Field.{u} := {V with v := w}
  refine ⟨U,dw,?_,fun _ h => h,fun _ h => h⟩
  refine restricted V U (fun g => e (.inl g)) ?_
  intro r a
  have hh (z : Point.{u}) : U.v z ∘ (fun g => e (.inl g)) = V.v z := funext (mem z)
  simp only [Guest.cut,List.map_map,hh]

variable {J : Type u} {X : Axis.{u}}

/-- A single obstruction for an entire list. All exponents use the same Boolean
table, before specialization to a prime or real exponent. -/
theorem omitted (h : GCH.{u}) (hj : #J < 2 ^ K) (G : J → Host C.{u} K) :
    (∀ q : ℕ, q.Prime → ∃ V : Field.{u}, Listed V ∧ Primes q V ∧
      ∀ j, receivesValue V (G j) = ⊥) ∧
    (∀ p : ℝ, 2 < p → ∃ V : Field.{u}, Listed V ∧ RealSpaces p V ∧
      ∀ j, receivesValue V (G j) = ⊥) := by
  obtain ⟨Y,A,hy,ne,hb⟩ := simultaneous h hj G
  have hg : #(Gen Y) ≤ fixedTheta :=
    (IU179.Tables.mk Y (fun _ _ _ => false)).card theta_uncountable.le hy
  constructor
  · intro q hq
    obtain ⟨V,hp,sm,hr⟩ := primeField A hy ne q hq
    obtain ⟨U,hu,le,pr,_⟩ := extendDense V sm hg
    exact ⟨U,hu,pr _ hp,fun j =>
      bot_unique ((le _).trans_eq (test_failure hb V (by norm_num : (2:ℝ)<4) hr j))⟩
  · intro p h2
    obtain ⟨V,hp,sm,hr⟩ := realField A hy p h2
    obtain ⟨U,hu,le,_,re⟩ := extendDense V sm hg
    exact ⟨U,hu,re _ hp,fun j =>
      bot_unique ((le _).trans_eq (test_failure hb V h2 hr j))⟩

def GroupField (A : TGroup.{u} → Prop) (V : Field.{u}) : Prop :=
  Listed V ∧ ∀ z, A (V.tgroup z)

def BanachField (p : ℝ) (V : Field.{u}) : Prop := Listed V ∧ RealSpaces p V

def Blocks (P : Field.{u} → Prop) : Prop :=
  ∀ (I : Type u), #I < 2 ^ K → ∀ F : I → Host C.{u} K,
    ∃ V, P V ∧ ∀ i, receivesValue V (F i) = ⊥

theorem group_block (h : GCH.{u}) (P : TGroup.{u} → Prop) (q : ℕ) (hq : q.Prime)
    (allow : ∀ T, metricAbelianClass K T → (∀ x : T.X, x ^ q = 1) → P T) :
    Blocks (GroupField P) := by
  intro I hi F
  obtain ⟨V,dv,hv,b⟩ := (omitted h hi F).1 q hq
  refine ⟨V,⟨dv,fun z => ?_⟩,b⟩
  obtain ⟨⟨hw,hm⟩,_,ex⟩ := hv z
  exact allow _ ⟨weight_mono hw theta_lt.le,hm⟩ ex

theorem all_blocks (h : GCH.{u}) :
    Blocks (GroupField (allMetricClass K.{u})) ∧
    Blocks (GroupField (metricAbelianClass K.{u})) ∧
    Blocks (GroupField (abelianClass K.{u})) ∧
    (∀ T : Set GroupIdentity, NontrivialVariety.{u} T →
      Blocks (GroupField (metricClass K.{u} T))) ∧
    ∀ p : ℝ, 2 < p → Blocks (BanachField.{u} p) := by
  refine ⟨group_block h _ 2 Nat.prime_two (fun _ hm _ => ⟨hm.1,hm.2.1⟩),
    group_block h _ 2 Nat.prime_two (fun _ hm _ => hm),
    group_block h _ 2 Nat.prime_two (fun _ hm _ => ⟨hm.1,hm.2.2⟩),?_,?_⟩
  · intro T ht
    obtain ⟨q,hq,hv⟩ := variety_prime T ht
    exact group_block h _ q hq (fun G hm ex => ⟨hm.1,hm.2.1,hv G.X hm.2.2 ex⟩)
  · intro p hp I hi G
    obtain ⟨V,dv,hv,b⟩ := (omitted h hi G).2 p hp
    exact ⟨V,⟨dv,hv⟩,b⟩

end FixedCardinal.SectionHost
