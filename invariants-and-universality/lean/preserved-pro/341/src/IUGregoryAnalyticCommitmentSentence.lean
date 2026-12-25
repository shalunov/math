import IUGregoryFiniteQuantification
import IUGregoryAnalyticCommitments
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Equiv.List
import Lean.Elab.Tactic.Omega

open Set Function
open scoped Classical
universe u

namespace InvariantsUniversality.GregoryFragment

def relationBit {n : ℕ} (i : Fin n) (j : ℕ) : Formula n :=
  .relation (2*j) (fun _ : Fin 1 => i)

def relationAsk {n : ℕ} (w : List ℕ) : Formula n :=
  .relation (2*Encodable.encode w+1) (id : Fin n → Fin n)

noncomputable def modelBits {D : Type u} (R : RelationTape D) (x : D) : Cantor :=
  fun j => decide (R 1 (2*j) fun _=>x)

def modelAsks {D : Type u} (R : RelationTape D) (n : ℕ) (s : Fin n → D) (w : List ℕ) : Prop :=
  R n (2*Encodable.encode w+1) s

theorem realize_relationBit {D : Type u} (R : RelationTape D) {n : ℕ}
    (s : Fin n → D) (i : Fin n) (j : ℕ) :
    (relationBit i j).realize R s ↔ modelBits R (s i) j = true := by
  change R 1 (2*j) (fun _ => s i) ↔ decide (R 1 (2*j) fun _=>s i) = true
  simp

theorem realize_relationAsk {D : Type u} (R : RelationTape D) {n : ℕ}
    (s : Fin n → D) (w : List ℕ) :
    (relationAsk w).realize R s ↔ modelAsks R n s w := Iff.rfl

noncomputable def Formula.closedTruth (n : ℕ) (P : Prop) : Formula n :=
  if P then .triv n else .neg (.triv n)

theorem Formula.realize_closedTruth {D : Type u} (R : RelationTape D) {n : ℕ}
    (P : Prop) (s : Fin n → D) : (Formula.closedTruth n P).realize R s ↔ P := by
  by_cases h : P <;> simp [Formula.closedTruth,Formula.realize,Formula.realize_triv,h]

noncomputable def persistSentence : Formula 0 :=
  .allIndexed fun (m : ℕ) => .allIndexed fun (n : ℕ) => .allIndexed fun (w : List ℕ) =>
    if h : m≤n then
      Formula.allTuple ((Formula.inj n).implies
        (((relationAsk w : Formula m).rename (Fin.castLE h)).implies (relationAsk w)))
    else .triv 0

theorem persistSentence_exact {D : Type u} (R : RelationTape D) :
    RawSatisfies R persistSentence ↔
      ∀ {m n : ℕ} (h : m≤n) (s : Fin n → D) (w : List ℕ),
        Injective s → modelAsks R m (s ∘ Fin.castLE h) w → modelAsks R n s w := by
  simp only [RawSatisfies,persistSentence,Formula.realize_allIndexed]
  constructor
  · intro h m n hmn s w hi hw
    have hs := h m n w
    simp only [dite_eq_left hmn,Formula.realize_allTuple,Formula.realize_implies,
      Formula.realize_inj,Formula.realize_rename,realize_relationAsk] at hs
    exact hs s hi hw
  · intro h m n w
    by_cases hmn : m≤n
    · simpa only [dite_eq_left hmn,Formula.realize_allTuple,Formula.realize_implies,
        Formula.realize_inj,Formula.realize_rename,realize_relationAsk] using
        (fun (s : Fin n → D) => h hmn s w)
    · simp only [dite_eq_right hmn,Formula.realize_triv]

noncomputable def agreeSentence : Formula 0 :=
  .allIndexed fun (n : ℕ) => .allIndexed fun (w : List ℕ) => .allIndexed fun (v : List ℕ) =>
    .allIndexed fun (i : ℕ) => if h : i<w.length ∧ i<v.length then
      Formula.allTuple ((Formula.inj n).implies ((relationAsk w).implies
        ((relationAsk v).implies (Formula.closedTruth n (w[i]'h.1 = v[i]'h.2)))))
    else .triv 0

theorem agreeSentence_exact {D : Type u} (R : RelationTape D) :
    RawSatisfies R agreeSentence ↔
    ∀ {n : ℕ} {s : Fin n → D} {w v : List ℕ},
      Injective s → modelAsks R n s w → modelAsks R n s v →
      ∀ i (hw : i<w.length) (hv : i<v.length), w[i]'hw = v[i]'hv := by
  simp only [RawSatisfies,agreeSentence,Formula.realize_allIndexed]
  constructor
  · intro h n s w v hi hw hv i hwi hvi
    have G := h n w v i
    simp only [dite_eq_left (show i<w.length ∧ i<v.length from ⟨hwi,hvi⟩),
      Formula.realize_allTuple,Formula.realize_implies,Formula.realize_inj,
      realize_relationAsk,Formula.realize_closedTruth] at G
    exact G s hi hw hv
  · intro h n w v i
    by_cases hr : i<w.length ∧ i<v.length
    · simp only [dite_eq_left hr,Formula.realize_allTuple,Formula.realize_implies,
        Formula.realize_inj,realize_relationAsk,Formula.realize_closedTruth]
      exact fun s hi hw hv=>h (s:=s) hi hw hv i hr.1 hr.2
    · simp only [dite_eq_right hr,Formula.realize_triv]

noncomputable def denseSentence : Formula 0 :=
  .allIndexed fun (m : ℕ) => .allIndexed fun (k : ℕ) =>
    Formula.allTuple ((Formula.inj m).implies (.someIndexed fun (l : ℕ) =>
      .someIndexed fun (w : List ℕ) =>
        if k≤w.length then .someExtra l ((Formula.inj (m+l)).andTwo (relationAsk w))
        else .neg (.triv m)))

theorem denseSentence_exact {D : Type u} (R : RelationTape D) :
    RawSatisfies R denseSentence ↔
    ∀ {m : ℕ} (s : Fin m → D), Injective s → ∀ k,
      ∃ (n : ℕ) (h : m≤n) (t : Fin n → D) (w : List ℕ),
        Injective t ∧ t ∘ Fin.castLE h = s ∧ k≤w.length ∧ modelAsks R n t w := by
  simp only [RawSatisfies,denseSentence,Formula.realize_allIndexed,Formula.realize_allTuple,
    Formula.realize_implies,Formula.realize_inj,Formula.realize_someIndexed]
  have test (m l k : ℕ) (w : List ℕ) (s : Fin m → D) :
      (if k≤w.length then Formula.someExtra l ((Formula.inj (m+l)).andTwo (relationAsk w))
        else Formula.neg (.triv m)).realize R s ↔
      k≤w.length ∧ ∃ t, t ∘ Fin.castAdd l = s ∧ Injective t ∧ modelAsks R (m+l) t w := by
    by_cases h : k≤w.length
    · rw [ite_eq_left h]
      simp only [h,true_and,Formula.realize_someExtra,Formula.realize_andTwo,
        Formula.realize_inj,realize_relationAsk]
    · rw [ite_eq_right h]
      simp [h,Formula.realize,Formula.realize_triv]
  constructor
  · intro h m s hi k
    obtain ⟨l,w,hw,t,ht,hin,hR⟩ := (h m k s hi).imp (fun l hl=>
      hl.imp (fun w hw=>(test m l k w s).mp hw))
    exact ⟨m+l,Nat.le_add_right m l,t,w,hin,ht,hw,hR⟩
  · intro h m k s hi
    obtain ⟨n,hn,t,w,hit,ht,hk,hw⟩ := h s hi k
    obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hn
    exact ⟨l,w,(test m l k w s).mpr ⟨hk,t,ht,hit,hw⟩⟩

def signRead {n : ℕ} (i : Fin n) (j : ℕ) (v : Bool) : Formula n :=
  if v then relationBit i j else .neg (relationBit i j)

theorem realize_signRead {D : Type u} (R : RelationTape D) {n : ℕ}
    (s : Fin n → D) (i : Fin n) (j : ℕ) (v : Bool) :
    (signRead i j v).realize R s ↔ modelBits R (s i) j = v := by
  cases v with
  | true => exact realize_relationBit R s i j
  | false =>
    change ¬R 1 (2*j) (fun _ => s i) ↔ decide (R 1 (2*j) fun _=>s i) = false
    simp

instance : Countable ForbiddenCylinder := by
  let f (b : ForbiddenCylinder) :
      Σ n : ℕ, (Fin n → Fin n → Bool) × (Fin n → ℕ) :=
    ⟨b.width,b.bits,b.digits⟩
  refine (show Injective f from ?_).countable
  rintro ⟨n,a,u⟩ ⟨m,b,v⟩ h
  have hn : n=m := congrArg Sigma.fst h
  subst m
  have he : (a,u) = (b,v) := (Sigma.mk.inj_iff.mp h).2 |> eq_of_heq
  cases Prod.mk.inj he with
  | intro h₁ h₂ =>
    subst b
    subst v
    rfl

noncomputable def avoidSentence (F : Set ForbiddenCylinder) : Formula 0 :=
  .allIndexed fun (n : ℕ) => .allIndexed fun (w : List ℕ) =>
    .allIndexed fun (b : ForbiddenCylinder) =>
      if h : b∈F ∧ b.width≤n ∧ b.width≤w.length then
        Formula.allTuple ((Formula.inj n).implies ((relationAsk w).implies
          (.neg ((Formula.allIndexed fun (i : Fin b.width) =>
            .allIndexed fun (j : Fin b.width) => signRead (Fin.castLE h.2.1 i) j.val (b.bits i j)).andTwo
              (Formula.closedTruth n (∀ i : Fin b.width,
                w[i.val]'(i.isLt.trans_le h.2.2) = b.digits i))))))
      else .triv 0

theorem avoidSentence_exact {D : Type u} (R : RelationTape D) (F : Set ForbiddenCylinder) :
    RawSatisfies R (avoidSentence F) ↔
    ∀ {n : ℕ} {s : Fin n → D} {w : List ℕ},
      Injective s → modelAsks R n s w → ∀ b∈F, ∀ (hn : b.width≤n) (hw : b.width≤w.length),
        ¬ ((∀ i j : Fin b.width, modelBits R (s (Fin.castLE hn i)) j.val = b.bits i j) ∧
          ∀ i : Fin b.width, w[i.val]'(i.isLt.trans_le hw) = b.digits i) := by
  simp only [RawSatisfies,avoidSentence,Formula.realize_allIndexed]
  constructor
  · intro h n s w hi hw b hb hbn hbw
    have H := h n w b
    simp only [dite_eq_left (show b∈F ∧ b.width≤n ∧ b.width≤w.length from ⟨hb,hbn,hbw⟩),
      Formula.realize_allTuple,Formula.realize_implies,Formula.realize_inj,
      realize_relationAsk,Formula.realize,Formula.realize_andTwo,Formula.realize_allIndexed,
      realize_signRead,Formula.realize_closedTruth] at H
    exact H s hi hw
  · intro h n w b
    by_cases hb : b∈F ∧ b.width≤n ∧ b.width≤w.length
    · simp only [dite_eq_left hb,Formula.realize_allTuple,Formula.realize_implies,
        Formula.realize_inj,realize_relationAsk,Formula.realize,Formula.realize_andTwo,
        Formula.realize_allIndexed,realize_signRead,Formula.realize_closedTruth]
      exact fun s hi hw => h hi hw b hb.1 hb.2.1 hb.2.2
    · simp only [dite_eq_right hb,Formula.realize_triv]

theorem rawSatisfies_andTwo {D : Type u} (R : RelationTape D) (p q : Formula 0) :
    RawSatisfies R (p.andTwo q) ↔ RawSatisfies R p ∧ RawSatisfies R q :=
  Formula.realize_andTwo R p q _

noncomputable def commitmentSentence (F : Set ForbiddenCylinder) : Formula 0 :=
  persistSentence.andTwo (agreeSentence.andTwo (denseSentence.andTwo (avoidSentence F)))

theorem commitmentSentence_exact {D : Type u} (R : RelationTape D) (F : Set ForbiddenCylinder) :
    RawSatisfies R (commitmentSentence F) ↔
      ∃ C : CommitmentTape (modelBits R) F, C.asks = modelAsks R := by
  simp only [commitmentSentence,rawSatisfies_andTwo,persistSentence_exact,agreeSentence_exact,
    denseSentence_exact,avoidSentence_exact]
  constructor
  · rintro ⟨h₁,h₂,h₃,h₄⟩
    exact ⟨⟨modelAsks R,h₁,h₂,h₃,h₄⟩,rfl⟩
  · rintro ⟨C,hC⟩
    rw [← hC]
    exact ⟨C.persist,C.agree,C.dense,C.avoids⟩

noncomputable def tapeOfCommit {D : Type u} {g : D → Cantor}
    {F : Set ForbiddenCylinder} (C : CommitmentTape g F) : RelationTape D :=
  fun n l s => if l%2=0 then n=1 ∧ ∃ j : Fin n, g (s j) (l/2) = true
    else ∃ w, l=2*Encodable.encode w+1 ∧ C.asks n s w

theorem modelBits_tapeOfCommit {D : Type u} {g : D → Cantor}
    {F : Set ForbiddenCylinder} (C : CommitmentTape g F) : modelBits (tapeOfCommit C) = g := by
  funext d j
  simp [modelBits,tapeOfCommit]

theorem modelAsks_tapeOfCommit {D : Type u} {g : D → Cantor}
    {F : Set ForbiddenCylinder} (C : CommitmentTape g F) : modelAsks (tapeOfCommit C) = C.asks := by
  funext n t w
  change (if (2*Encodable.encode w+1)%2=0 then _ else _) = _
  rw [ite_eq_right (show (2*Encodable.encode w+1)%2≠0 by omega)]
  apply propext
  constructor
  · rintro ⟨v,e,hv⟩
    have he : Encodable.encode w = Encodable.encode v := by omega
    exact (Encodable.encode_injective he).symm ▸ hv
  · exact fun h=>⟨w,rfl,h⟩

noncomputable def distinctBitsSentence : Formula 0 :=
  Formula.allTuple (n:=2)
    ((Formula.allIndexed fun (j : ℕ) =>
      ((relationBit 0 j).implies (relationBit 1 j)).andTwo
        ((relationBit 1 j).implies (relationBit 0 j))).implies (.equal 0 1))

theorem distinctBitsSentence_exact {D : Type u} (R : RelationTape D) :
    RawSatisfies R distinctBitsSentence ↔ Injective (modelBits R) := by
  simp only [RawSatisfies,distinctBitsSentence,Formula.realize_allTuple,Formula.realize_implies,
    Formula.realize_allIndexed,Formula.realize_andTwo,realize_relationBit,Formula.realize]
  have e (b c : Bool) : b=c ↔ (b=true ↔ c=true) := by cases b <;> cases c <;> simp
  constructor
  · intro h x y hxy
    let t : Fin 2 → D := fun i=>if i.val=0 then x else y
    have ht (j : ℕ) : (modelBits R (t 0) j = true ↔ modelBits R (t 1) j = true) :=
      (e _ _).mp (congrFun hxy j)
    exact h t (fun j=>⟨(ht j).mp,(ht j).mpr⟩)
  · intro h t ht
    apply h
    funext j
    exact (e _ _).mpr ⟨(ht j).1,(ht j).2⟩

noncomputable def infiniteDomainSentence : Formula 0 :=
  Formula.allIndexed (fun n : ℕ => Formula.neg ((Formula.neg (Formula.inj n)).allTuple))

theorem infiniteDomainSentence_exact {D : Type u} (R : RelationTape D) :
    RawSatisfies R infiniteDomainSentence ↔ Infinite D := by
  simp only [RawSatisfies,infiniteDomainSentence,Formula.realize_allIndexed,Formula.realize,
    Formula.realize_allTuple,Formula.realize_inj,not_forall,not_not]
  constructor
  · intro h
    rcases finite_or_infinite D with hf|hi
    · let : Finite D := hf
      let : Fintype D := Fintype.ofFinite D
      obtain ⟨t,ht⟩ := h (Fintype.card D+1)
      have hc := Fintype.card_le_of_injective t ht
      rw [Fintype.card_fin] at hc
      omega
    · exact hi
  · intro h n
    exact ⟨fun i => Infinite.natEmbedding D i.val,
      fun _ _ e=>Fin.ext ((Infinite.natEmbedding D).injective e)⟩

/-- The actual one-sentence expansion used for analytic potential
enumerations. Cardinality and separation by real bits are enforced,
not treated as hidden structural model hypotheses. -/
noncomputable def analyticCommitmentSentence (F : Set ForbiddenCylinder) : Formula 0 :=
  distinctBitsSentence.andTwo (infiniteDomainSentence.andTwo (commitmentSentence F))

theorem analyticCommitmentSentence_exact {D : Type u} (R : RelationTape D) (F : Set ForbiddenCylinder) :
    RawSatisfies R (analyticCommitmentSentence F) ↔
      Injective (modelBits R) ∧ Infinite D ∧
      ∃ C : CommitmentTape (modelBits R) F, C.asks = modelAsks R := by
  rw [analyticCommitmentSentence,rawSatisfies_andTwo,rawSatisfies_andTwo,
    distinctBitsSentence_exact,infiniteDomainSentence_exact,commitmentSentence_exact]

theorem analyticCommitmentSentence_expansion {D : Type u} (g : D → Cantor)
    (F : Set ForbiddenCylinder) :
    (∃ R : RelationTape D, modelBits R = g ∧ RawSatisfies R (analyticCommitmentSentence F)) ↔
      Injective g ∧ Infinite D ∧ Nonempty (CommitmentTape g F) := by
  constructor
  · rintro ⟨R,hg,hR⟩
    obtain ⟨h₁,h₂,C,_⟩ := (analyticCommitmentSentence_exact R F).mp hR
    exact ⟨hg ▸ h₁,h₂,hg ▸ ⟨C⟩⟩
  · rintro ⟨h₁,h₂,⟨C⟩⟩
    refine ⟨tapeOfCommit C,modelBits_tapeOfCommit C,?_⟩
    apply (analyticCommitmentSentence_exact _ F).mpr
    have adapt (d : D→Cantor) (hd : g=d) : ∃ C' : CommitmentTape d F, C'.asks=C.asks := by
      subst d
      exact ⟨C,rfl⟩
    have hd := (modelBits_tapeOfCommit C).symm
    obtain ⟨C',hC'⟩ := adapt _ hd
    exact ⟨hd ▸ h₁,h₂,C',hC'.trans (modelAsks_tapeOfCommit C).symm⟩

end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.commitmentSentence_exact

#print axioms InvariantsUniversality.GregoryFragment.analyticCommitmentSentence_expansion
