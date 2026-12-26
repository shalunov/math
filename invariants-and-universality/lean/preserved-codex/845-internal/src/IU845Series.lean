import IU845RatioLaw
namespace IU845
universe u
variable {M : Type u} [L.Structure M] {b : Base M}
variable {w C coin z o Y q μ f A B v u' t : M}

def BorelSequence (w C f : M) := Graph f (fun i => i ∈ₘ w) (Borel w C)
def SeqUnion (f A : M) := ∀ x, x ∈ₘ A ↔ ∃ i B, At f i B ∧ x ∈ₘ B
def Initial (f i A : M) := ∀ x, x ∈ₘ A ↔ ∃ j B, j ∈ₘ i ∧ At f j B ∧ x ∈ₘ B
def PairwiseDisjoint (f : M) := ∀ i j A B, i ≠ j → At f i A → At f j B → Disjoint A B

theorem BorelSequence.union (g : BorelSequence w C f) (Z : ZF M) :
    ∃ A, Borel w C A ∧ SeqUnion f A := by
  let P (i x : M) := ∃ B, At f i B ∧ x ∈ₘ B
  have d : D (fun v : Fin 2 → M => P (v 0) (v 1)) := by
    unfold P
    by_formula
  obtain ⟨A,ba,e⟩ := Z.borelSome w C P d (by
    intro i iw
    obtain ⟨B,ib⟩ := Graph.get g iw
    exact ⟨B,(Graph.pair g ib).2,fun x => ⟨fun xb => ⟨B,ib,xb⟩,
      fun ⟨_,it,xt⟩ => Graph.uniq g it ib ▸ xt⟩⟩)
  exact ⟨A,ba,fun x => (e x).trans ⟨fun ⟨i,_,h⟩ => ⟨i,h⟩,
    fun ⟨i,B,ib,xb⟩ => ⟨i,(Graph.pair g ib).1,B,ib,xb⟩⟩⟩

theorem BorelSequence.initial (g : BorelSequence w C f) (Z : ZF M)
    (s : Scope w C coin z o Y q) (i : M) :
    ∃ A, Borel w C A ∧ Initial f i A := by
  let P (j x : M) := ∃ B, j ∈ₘ i ∧ At f j B ∧ x ∈ₘ B
  have d : D (fun v : Fin 2 → M => P (v 0) (v 1)) := by
    unfold P
    by_formula
  obtain ⟨A,ba,e⟩ := Z.borelSome w C P d (by
    intro j jw
    by_cases ji : j ∈ₘ i
    · obtain ⟨B,jb⟩ := Graph.get g jw
      exact ⟨B,(Graph.pair g jb).2,fun x => ⟨fun xb => ⟨B,ji,jb,xb⟩,
        fun ⟨_,_,jt,xt⟩ => Graph.uniq g jt jb ▸ xt⟩⟩
    · exact ⟨z,(scopeEmptyValue Z s).1,fun x => iff_of_false (s.2.2.2.1 x)
        (fun ⟨_,h,_⟩ => ji h)⟩)
  exact ⟨A,ba,fun x => (e x).trans ⟨fun ⟨j,_,h⟩ => ⟨j,h⟩,
    fun ⟨j,B,ji,jb,xb⟩ => ⟨j,(Graph.pair g jb).1,B,ji,jb,xb⟩⟩⟩

/-- If z is in the sum, a remainder smaller than its strict margin
forces z to lie in the first term. -/
theorem Good.margin (ht : Good b t) {x : Fr b} (h : Has t x) :
    ∃ p, Frac b.w p ∧ (∃ i j, OP i j p ∧ ¬ EmptySet i) ∧
      ∀ A B, Good b A → Good b B → CutSum b.w A B t → ¬ p ∈ₘ B → Has A x := by
  obtain ⟨y,hy,l⟩ := ht.round h
  obtain ⟨d,dp,xd⟩ := Fr.gap l
  obtain ⟨p,c⟩ := codeEx d
  have dy := le_trans (le_add_of_nonneg_left (Fr.nn x)) xd.le
  refine ⟨p,c.frac.mpr (dy.trans_lt (ht.lt hy)),c.positive.mpr dp,?_⟩
  intro A B ha hb sum np
  by_cases na : EmptySet A
  · have e : t = B := by
      rcases sum with ⟨_,g⟩|⟨e,g⟩|⟨e,_⟩
      · exact g.symm
      · exact g.symm.trans (b.Z.emptyEq na e)
      · exact (e na).elim
    subst B
    exact (np ((ht.iff c).mpr (ht.down hy dy))).elim
  by_cases nb : EmptySet B
  · have e : t = A := by
      rcases sum with ⟨e,_⟩|⟨_,g⟩|⟨_,e,_⟩
      · exact (na e).elim
      · exact g.symm
      · exact (e nb).elim
    exact e ▸ h
  obtain ⟨i,j,ia,jb,lt⟩ := (sum.sumAt ha hb na nb y).mp hy
  have jd : j ≤ d := le_of_not_gt fun t' => np (hb.mem c jb t')
  exact ha.down ia (le_of_not_gt fun ix => lt.not_ge ((add_le_add ix.le jd).trans xd.le))

def PartialGraph (w C μ f h : M) :=
  Graph h (fun i => i ∈ₘ w) (UnitCut w) ∧
  ∀ i, i ∈ₘ w → ∀ v, At h i v ↔ ∃ B, Initial f i B ∧ Borel w C B ∧ At μ B v

theorem partial_graph (Z : ZF M) (s : Scope w C coin z o Y q)
    (law : FiniteLaw w μ (Borel w C)) (g : BorelSequence w C f) :
    ∃ h, PartialGraph w C μ f h := by
  let P (i v : M) := ∃ B, Initial f i B ∧ At μ B v
  have d : D (fun u : Fin 2 → M => P (u 0) (u 1)) := by
    unfold P Initial
    by_formula
  have un : ∀ i, i ∈ₘ w → ∃! v, P i v := by
    intro i _
    obtain ⟨B,bb,init⟩ := g.initial Z s i
    obtain ⟨v,bv⟩ := law.1.get bb
    refine ⟨v,⟨B,init,bv⟩,?_⟩
    rintro t' ⟨D',e,dt⟩
    rw [Z.ext D' B (fun x => (e x).trans (init x).symm)] at dt
    exact law.1.uniq dt bv
  have ran : ∀ i, i ∈ₘ w → ∀ v, P i v → UnitCut w v :=
    fun _ _ _ ⟨_,_,h⟩ => (law.1.pair h).2
  obtain ⟨h,gh,e⟩ := Z.formGraph w P (UnitCut w) d un ran
  exact ⟨h,gh,fun i iw v => (e i iw v).trans
    ⟨fun ⟨B,t,h⟩ => ⟨B,t,(law.1.pair h).1,h⟩,fun ⟨B,t,_,h⟩ => ⟨B,t,h⟩⟩⟩

theorem partial_limit (Z : ZF M) (s : Scope w C coin z o Y q)
    (law : FiniteLaw w μ (Borel w C)) (g : BorelSequence w C f)
    (un : SeqUnion f A) (av : At μ A v) {h : M} (ph : PartialGraph w C μ f h) :
    ∀ p, p ∈ₘ v ↔ ∃ i t, At h i t ∧ p ∈ₘ t := by
  let R (i x : M) := x ∈ₘ A ∧ ¬ ∃ j B, j ∈ₘ i ∧ At f j B ∧ x ∈ₘ B
  have d : D (fun u : Fin 2 → M => R (u 0) (u 1)) := by
    unfold R
    by_formula
  have ex : ∀ i, i ∈ₘ w → ∃ D, Borel w C D ∧ ∀ x, x ∈ₘ D ↔ R i x := by
    intro i _
    obtain ⟨B,bb,init⟩ := g.initial Z s i
    obtain ⟨D,diff⟩ := Z.hasDiff A B
    exact ⟨D,Borel.diff s.1 (law.1.pair av).1 bb Z diff,fun x =>
      (diff x).trans (and_congr_right fun _ => not_congr (init x))⟩
  obtain ⟨seq,gr,e⟩ := Z.setSequence w R (Borel w C) d ex
  have dec : Decreasing seq := by
    intro i j S T ij is' jt x xt
    obtain ⟨xa,ne⟩ := (e j T jt x).mp xt
    apply (e i S is' x).mpr
    refine ⟨xa,?_⟩
    rintro ⟨k,B,ki,kb,xb⟩
    exact ne ⟨k,B,Z.natTrans s.1 j (gr.pair jt).1 i ij k ki,kb,xb⟩
  have van : Vanishes seq := by
    intro x
    by_cases xa : x ∈ₘ A
    · obtain ⟨i,B,ib,xb⟩ := (un x).mp xa
      obtain ⟨j,ij,jw⟩ := s.1.1.2 i (Graph.pair g ib).1
      obtain ⟨T,jt⟩ := gr.get jw
      exact ⟨j,T,jt,fun xt => ((e j T jt x).mp xt).2 ⟨i,B,(ij i).mpr (.inr rfl),ib,xb⟩⟩
    · obtain ⟨i,_,iw⟩ := s.1.1.1
      obtain ⟨T,it⟩ := gr.get iw
      exact ⟨i,T,it,fun xt => xa ((e i T it x).mp xt).1⟩
  have sub {i B} (init : Initial f i B) : Sub B A := by
    intro x xb
    obtain ⟨j,T,_,jt,xt⟩ := (init x).mp xb
    exact (un x).mpr ⟨j,T,jt,xt⟩
  intro p
  constructor
  · intro pv
    let b : Base M := ⟨Z,w,s.1⟩
    have hv : Good b v := (law.1.pair av).2
    obtain ⟨x,c⟩ := codeFrac b (hv.1 _ pv)
    obtain ⟨r,fr,pos,gap⟩ := hv.margin ((hv.iff c).mp pv)
    obtain ⟨i,T,t,it,tt,n⟩ := law.2.2.2 seq gr dec van r fr pos
    obtain ⟨B,bb,init⟩ := g.initial Z s i
    obtain ⟨u',bu⟩ := law.1.get bb
    have dis : Disjoint B T := fun k kb kt => ((e i T it k).mp kt).2 ((init k).mp kb)
    have uni : Union B T A := by
      intro k
      rw [e i T it k]
      exact ⟨fun ka => or_iff_not_imp_left.mpr fun n' => ⟨ka,fun r' => n' ((init k).mpr r')⟩,
        fun h' => h'.elim (sub init k) And.left⟩
    have hu : Good b u' := (law.1.pair bu).2
    have l := gap u' t hu (law.1.pair tt).2 (law.2.2.1 B T A u' t v dis uni bu tt av) n
    exact ⟨i,u',(ph.2 i (gr.pair it).1 u').mpr ⟨B,init,bb,bu⟩,(hu.iff c).mpr l⟩
  · rintro ⟨i,t,it,pt⟩
    obtain ⟨B,init,_,bt⟩ := (ph.2 i (ph.1.pair it).1 t).mp it
    exact law.mono Z s.1 bt av (sub init) p pt

end IU845
