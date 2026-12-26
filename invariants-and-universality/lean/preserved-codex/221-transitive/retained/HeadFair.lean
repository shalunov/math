import HeadCategory

open IU823
open ZFSet (pair)
open Function
open scoped Classical
noncomputable section
namespace InternalRHead
variable {M : IU823.U} {Z : IU823.TransitiveZF M} {α β γ : Type}
set_option maxHeartbeats 220000
set_option maxRecDepth 4096
open InvariantsUniversality.Chapter8
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.DegreeObstructions (actualDegree ActualDegrees)
open IU1082 (nat)
variable {I : Type} {A : SortM Z I} {T : Box Z α} {x y : α → ℕ}
open MeasureTheory Set Filter
open InvariantsUniversality.JPCube (fairHaar)

theorem compact_cylinder (e : Numbering A) (k : ℕ) (s : Samples A) :
    IsCompact (cylinder e k s) := by
  have h : cylinder e k s = ⋂ i, ⋂ (_ : e.num i < k), ⋂ j : ℕ, ⋂ (_ : j < k),
      {r : I → Tape | r i j = arr s i j} := by
    ext r
    simp only [cylinder,Set.mem_ofPred,Set.mem_iInter]
  rw [h]
  apply IsClosed.isCompact
  exact isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_iInter fun j =>
    isClosed_iInter fun _ => isClosed_eq
      ((continuous_apply j : Continuous (fun x : Tape => x j)).comp
        (continuous_apply i : Continuous (fun x : I → Tape => x i))) continuous_const

theorem openHits (e : Numbering A) (w : Cover M) (n k : ℕ) :
    IsOpen {r | Hits e w n k r} := by
  apply isOpen_iff_forall_mem_open.mpr
  rintro x ⟨l,s,lt,h,hx⟩
  exact ⟨cylinder e l s,fun _ hy => ⟨l,s,lt,h,hy⟩,open_cylinder e l s,hx⟩

def Possible (e : Numbering A) (w v : Cover M) (n m i : ℕ) : Prop :=
  ∃ r, r ∈ cylinder e (lengthAt i) (pt e i) ∧ r ∉ opens e w n ∧ r ∉ opens e v m

/-- Compactness turns an external closed-set test into bounded tests
on internal arrays. All finite bit patterns occur in the model. -/
theorem possible_iff (e : Numbering A) (w v : Cover M) (n m i : ℕ) :
    Possible e w v n m i ↔
    ∀ k : ℕ, ∃ s : Samples A, arr s ∈ cylinder e (lengthAt i) (pt e i) ∧
      ¬ (Hits e w n k (arr s) ∨ Hits e v m k (arr s)) := by
  constructor
  · rintro ⟨r,hr,hw,hv⟩ k
    obtain ⟨j,hj,hk,hrj⟩ := extendAt (e:=e) (i:=i) hr k
    refine ⟨pt e j,hj.2,?_⟩
    have le : r ∈ cylinder e k (pt e j) :=
      fun a ha b hb => hrj _ (lt_of_lt_of_le ha hk) _ (lt_of_lt_of_le hb hk)
    exact fun h => h.elim (fun t => hw (t.mem le)) (fun t => hv (t.mem le))
  · intro h
    by_contra ne
    let U := fun k => {r | Hits e w n k r} ∪ {r | Hits e v m k r}
    have cover : cylinder e (lengthAt i) (pt e i) ⊆ ⋃ k, U k := by
      intro r hr
      by_cases q : r ∈ opens e w n
      · obtain ⟨l,s,hs,rs⟩ := q
        exact Set.mem_iUnion.mpr ⟨l,.inl ⟨l,s,le_rfl,hs,rs⟩⟩
      · have p : r ∈ opens e v m := Classical.byContradiction fun t => ne ⟨r,hr,q,t⟩
        obtain ⟨l,s,hs,rs⟩ := p
        exact Set.mem_iUnion.mpr ⟨l,.inr ⟨l,s,le_rfl,hs,rs⟩⟩
    obtain ⟨F,hF⟩ := (compact_cylinder e (lengthAt i) (pt e i)).elim_finite_subcover U
      (fun k => (openHits e w n k).union (openHits e v m k)) cover
    obtain ⟨k,hk⟩ := F.finite_toSet.bddAbove
    obtain ⟨s,hs,hns⟩ := h k
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp (hF hs)
    obtain ⟨jf,hj⟩ := Set.mem_iUnion.mp hj
    apply hns
    rcases hj with ⟨l,t,hl,ht⟩|⟨l,t,hl,ht⟩
    · exact .inl ⟨l,t,hl.trans (hk jf),ht⟩
    · exact .inr ⟨l,t,hl.trans (hk jf),ht⟩

theorem codedPossible (e : Numbering A) (w v : Cover M) (n m : ℕ) (hx : Num T x) :
    D T (fun a => Possible e w v n m (x a)) := by
  let S := (maps A (reals Z)).toBox
  let P := T.prod (N Z)
  have i := (hx.up (N Z)).up S
  have y := V.snd P S
  have hi := codedCylinder e (r:=Prod.snd)
    (s:=fun a : (α × ℕ) × Samples A => centre e (x a.1.1).unpair.2) y (codedCentre e i.right) i.left
  have k := (Num.last T).up S
  have u := codedHits e w (s:=Prod.snd) (Num.const n) k y
  have z := codedHits e v (s:=Prod.snd) (Num.const m) k y
  exact (D.each (N Z) (D.some S (hi.and (u.or z).not))).congr
    fun a => (possible_iff e w v n m (x a)).symm

theorem meet_fair (e : Numbering A) (w v : Cover M)
    (hw : Valid e .fair w) (hv : Valid e .fair v) :
    ∃ r : Samples A, Good e .fair w (arr r) ∧ Good e .fair v (arr r) := by
  obtain ⟨r,⟨n,hn⟩,m,hm⟩ := ((fair_semantics e w hw).and (fair_semantics e v hv)).exists
  let P := Possible e w v n m
  let step (_ i j : ℕ) := Extends e i j ∧ P j
  have h0 : P (Nat.pair 0 0) := by
    refine ⟨r,?_,hn,hm⟩
    intro i hi
    simp [lengthAt] at hi
  let B := (N Z).prod (N Z)
  have i := (Num.last (N Z)).up (N Z)
  have j := Num.last B
  have h := (codedExtends e i j).and (codedPossible e w v n m j)
  have go (l a : ℕ) (ha : P a) : ∃ b, step l a b := by
    obtain ⟨x,hx,p,q⟩ := ha
    obtain ⟨b,hb,_,xb⟩ := extendAt (e:=e) (i:=a) hx 0
    exact ⟨b,hb,x,xb,p,q⟩
  obtain ⟨c,hc,hp,he⟩ := branch (Z:=Z) P _ h0 step h go (fun _ _ _ t => t.2)
  obtain ⟨s,hs⟩ := limit_point e hc fun l => (he l).1
  have grow : StrictMono (fun l => lengthAt (c l)) :=
    strictMono_nat_of_lt_succ fun l => (he l).1.1
  have avoid (u : Cover M) (d : ℕ)
      (h : ∀ l, ∃ x, x ∈ cylinder e (lengthAt (c l)) (pt e (c l)) ∧ x ∉ opens e u d) :
      arr s ∉ opens e u d := by
    rintro ⟨l,b,hb,sb⟩
    obtain ⟨x,hx,ne⟩ := h l
    have hit : Hits e u d (lengthAt (c l)) (arr s) := ⟨l,b,grow.id_le l,hb,sb⟩
    exact ne ((fromPoint hit (hs l)).mem hx)
  exact ⟨s,⟨n,avoid w n fun l => (hp l).imp fun _ t => ⟨t.1,t.2.1⟩⟩,
    ⟨m,avoid v m fun l => (hp l).imp fun _ t => ⟨t.1,t.2.2⟩⟩⟩

theorem common (e : Numbering A) (m : Mode) {p q : Samples A → Prop}
    (hp : Typically e m p) (hq : Typically e m q) : ∃ s, p s ∧ q s := by
  obtain ⟨w,hw,pw⟩ := hp
  obtain ⟨v,hv,qv⟩ := hq
  have meet : ∃ s : Samples A, Good e m w (arr s) ∧ Good e m v (arr s) := by
    cases m
    · exact meet_fair e w v hw hv
    · exact meet_category e w v hw hv
  obtain ⟨s,hs,ts⟩ := meet
  exact ⟨s,pw s hs,qv s ts⟩

end InternalRHead
