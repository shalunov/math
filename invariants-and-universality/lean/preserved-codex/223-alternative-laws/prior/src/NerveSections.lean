import NerveFair

/-! Conditional proof obligations about arbitrary *model-coded* events.
No quantifier in these measure rules ranges over arbitrary ambient tests.
There are no degree, support or output hypotheses in the rules. -/

open IU823
open IU1082 (real nat)
open ZFSet (pair)
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.MissingMass (join)
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.JPCube (fairHaar)
noncomputable section
namespace IU223
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

variable {M : U} {Z : TransitiveZF M} {α : Type*} {I J : Type} {A : Box Z α}

structure FairRules (Z : TransitiveZF M) : Prop where
  proper : ¬ Full (M:=M) (fun _ => False)
  coded : ∃ w ∈ M, ∀ s ∈ M, s ⊆ (Re Z).set →
    (s ∈ w ↔ Full fun x : R M => real x.val ∈ s)
  sequence : ∀ {p : ℕ × R M → Prop}, D ((N Z).prod (Re Z)) p →
    (∀ i, Full (fun x => p (i,x))) → Full (fun x => ∀ i, p (i,x))
  transpose : ∀ {p : R M × R M → Prop}, D ((Re Z).prod (Re Z)) p →
    (Full fun x => Full fun y => p (x,y)) → Full fun y => Full fun x => p (x,y)
  resample : ∀ {p : R M → Prop}, D (Re Z) p → ∀ s : Finset ℕ,
    (Full fun x => Full fun y => p (mix Z s x y)) ↔ Full p

theorem FairRules.sections (Q : FairRules Z) {β : Type*} {B : Box Z β}
    {p : β × R M → Prop} (h : D (B.prod (Re Z)) p) :
    D B (fun b => Full (fun x => p (b,x))) := by
  let t (b : β) := ZFSet.range fun x : {r : R M // p (b,r)} => real x.val.val
  have sub (b : β) : t b ⊆ (Re Z).set := by
    intro u hu
    obtain ⟨x,rfl⟩ := ZFSet.mem_range.mp hu
    exact ((Re Z).spec _).mpr ⟨x.val,rfl⟩
  have e (b : β) (x : R M) : real x.val ∈ t b ↔ p (b,x) := by
    unfold t
    rw [ZFSet.mem_range]
    constructor
    · rintro ⟨⟨r,hr⟩,he⟩
      have u : r = x := Subtype.ext (IU1082.real_injective he)
      exact u ▸ hr
    · exact fun hx => ⟨⟨x,hx⟩,rfl⟩
  have v : V B t := V.subset (Re Z) sub (h.congr fun a => (e _ _).symm)
  obtain ⟨w,hw,eq⟩ := Q.coded
  apply (v.mem (V.const hw)).congr
  intro b
  rw [eq _ (v.memM b) (sub b)]
  simp only [e]

theorem finite_stage (Z : TransitiveZF M) (y : R M) (n : ℕ) :
    {r : U | r ∈ (stage Z y n).val}.Finite := by
  classical
  induction n with
  | zero => exact Set.finite_empty.subset (fun r h => (ZFSet.notMem_empty r h).elim)
  | succ n ih =>
    have base : {r | leaf y.val r}.Finite := by
      unfold leaf
      simp only [Set.ofPred_or,Set.ofPred_eq_eq_singleton]
      exact Set.Finite.union (Set.finite_singleton _) (Set.Finite.union (Set.finite_singleton _)
        (Set.Finite.union (Set.finite_singleton _) (Set.Finite.union
          (Set.finite_singleton _) (Set.finite_singleton _))))
    have extra : ∀ f g : U, {r | node f g r}.Finite := by
      intro f g
      unfold node
      simp only [Set.ofPred_or,Set.ofPred_eq_eq_singleton]
      exact Set.Finite.union (Set.finite_singleton _) (Set.Finite.union (Set.finite_singleton _)
        (Set.Finite.union (Set.finite_singleton _) (Set.finite_singleton _)))
    apply (ih.union (base.union (ih.biUnion (fun f _ => ih.biUnion (fun g _ => extra f g))))).subset
    intro r h
    rcases ((stage_succ Z y n r).mp h).2 with h|h|⟨f,g,hf,hg,hn⟩
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (Set.mem_iUnion₂.mpr ⟨f.val,hf,Set.mem_iUnion₂.mpr ⟨g.val,hg,hn⟩⟩))

theorem seq_injective : Function.Injective (fun x : R M => seqCode (bit x.val)) := by
  intro x y h
  apply Subtype.ext
  funext i
  have e := IU1082.nat_injective (congrFun (IU1082.graph_injective h) i)
  change (x.val i).toNat = (y.val i).toNat at e
  cases ex : x.val i <;> cases ey : y.val i <;> simp_all

variable (Q : FairRules Z)
include Q

theorem full_cone {p : R M × R M → Prop} (hp : D ((Re Z).prod (Re Z)) p)
    (y : R M)
    (h : ∀ r : R M, ActualTuringLe r.val y.val → Full fun x => p (r,x)) :
    Full (fun x => ∀ r : R M, ActualTuringLe r.val y.val → p (r,x)) := by
  let b := (N Z).prod (Re Z)
  let f (t : ℕ × R M) := ∀ r : R M, seqCode (bit r.val) ∈ (stage Z y t.1).val → p (r,t.2)
  have c : D b f := by
    have hi : Num b Prod.fst := V.fst _ _
    have v := (V.stage (p:=fun _ => y) (V.const y.property) hi).up (Re Z)
    have t := V.snd b (Re Z)
    have u := V.seq (A:=b.prod (Re Z)) (x:=fun a => bit a.2.val)
      ((t.up (N Z)).bit (x:=fun a : ((ℕ × R M) × R M) × ℕ => a.1.2.val) (Num.last _))
    have d := hp.comp (B:=b.prod (Re Z)) (r:=fun a => (a.2,a.1.2))
      (t.pairing ((V.snd (N Z) (Re Z)).up _))
    exact D.each (Re Z) ((u.mem v).imp d)
  have q : ∀ i : ℕ, Full (fun x => f (i,x)) := by
    intro i
    have fin := (finite_stage Z y i).preimage (seq_injective (M:=M)).injOn
    have H := full_finite Z fin.toFinset (f:=fun r x => p (r,x)) (fun r hr =>
      h r ((Turing_stage Z y r.val).mpr ⟨i,fin.mem_toFinset.mp hr⟩))
    exact H.mono fun _ e r hr => e r (fin.mem_toFinset.mpr hr)
  apply (Q.sequence c q).mono
  intro x hx r hr
  obtain ⟨i,hi⟩ := (Turing_stage Z y r.val).mp hr
  exact hx i r hi

theorem full_lower {p : R M × R M → Prop} (hp : D ((Re Z).prod (Re Z)) p)
    {d : U} (hd : IsDeg M d)
    (h : ∀ r : R M, lower r d → Full fun x => p (r,x)) :
    Full (fun x => ∀ r : R M, lower r d → p (r,x)) := by
  obtain ⟨y,rfl⟩ := hd
  simp only [lower_deg] at h ⊢
  exact full_cone Q hp y h

theorem full_nonempty {p : R M → Prop} (h : Full p) : ∃ x, p x := by
  by_contra hn
  exact Q.proper (h.mono fun x hx => hn ⟨x,hx⟩)

theorem positive_of_full {p : R M → Prop} (h : Full p) : Positive p := by
  intro n
  obtain ⟨_,hp,hn⟩ := full_nonempty Q (h.both Z n)
  exact hn hp

end IU223
