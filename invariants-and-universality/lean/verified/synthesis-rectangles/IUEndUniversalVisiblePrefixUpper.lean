import IUEndExactControlledHaar

open Set Function Ordinal Order MeasureTheory
open scoped Classical Topology ENNReal
namespace InvariantsUniversality.Chapter18
open InvariantsUniversality.Chapter4.Interval
noncomputable section
universe u f

variable {a : Ordinal.{u}} {X : Type f} [MeasurableSpace X]

/-- Every actually occurring vertex over a parameter in X, not a
single fixed prefix class. We retain the input point throughout all
descendant operations, including at limit ranks. -/
abbrev EndUniversalSeen (L : LadderSystem.{u}) (f : X→(FS L a).carrier) (r : Rank a) :=
  {q : X × (FS L r.1).carrier // ∃ p,(FS L r.1).rel q.2 (bankRead L a r.1 (f q.1) p)}

def endUniversalSeenRel {L : LadderSystem.{u}} {f : X→(FS L a).carrier} {r : Rank a}
    (p q : EndUniversalSeen L f r) : Prop := (FS L r.1).rel p.1.2 q.1.2

/-- The existing descendant construction consumes only occurrence, so
it can be reused through the universal rank-zero prefix. -/
def endUniversalSeenAsCovered (L : LadderSystem.{u}) (f : X→(FS L a).carrier) {r : Rank a}
    (x : EndUniversalSeen L f r) : Covered L 0 (FS L a).point r :=
  ⟨(⟨f x.val.1,fun _ hr=>False.elim (not_lt_zero hr)⟩,x.val.2),x.property⟩

def endUniversalSeenChild (L : LadderSystem.{u}) (f : X→(FS L a).carrier) {r : Rank a}
    (n : ℕ) (x : EndUniversalSeen L f r) : EndUniversalSeen L f (childPos L r n) :=
  ⟨(x.val.1,(children L r.1).get n x.val.2),(coveredChild L n (endUniversalSeenAsCovered L f x)).property⟩

theorem endUniversalSeenChild_measurable (L : LadderSystem.{u}) (f : X→(FS L a).carrier) {r : Rank a}
    (n : ℕ) : Measurable (endUniversalSeenChild (r:=r) L f n) :=
  ((measurable_fst.comp measurable_subtype_coe).prodMk
    (((children L r.1).meas n).comp (measurable_snd.comp measurable_subtype_coe))).subtype_mk

def endUniversalSeenChildAt (L : LadderSystem.{u}) (f : X→(FS L a).carrier) {r p : Rank a}
    (n : ℕ) (h : childPos L r n=p) : EndUniversalSeen L f r→EndUniversalSeen L f p := by
  subst p
  exact endUniversalSeenChild L f n

theorem endUniversalSeenChildAt_measurable (L : LadderSystem.{u}) (f : X→(FS L a).carrier) {r p : Rank a}
    (n : ℕ) (h : childPos L r n=p) : Measurable (endUniversalSeenChildAt L f n h) := by
  subst p
  exact endUniversalSeenChild_measurable L f n

omit [MeasurableSpace X] in
theorem endUniversalSeenChildAt_value (L : LadderSystem.{u}) (f : X→(FS L a).carrier) {r p : Rank a}
    (n : ℕ) (h : childPos L r n=p) (x : EndUniversalSeen L f r) :
    (endUniversalSeenChildAt L f n h x).val.2 =
      (coveredChildAt L n h (endUniversalSeenAsCovered L f x)).val.2 := by
  subst p
  rfl

omit [MeasurableSpace X] in
theorem endUniversalSeenSuccCompare (L : LadderSystem.{u}) (f : X→(FS L a).carrier) {r p : Rank a}
    (hpos : 0<r.1) (htag : ∀ n,(children L r.1).tag n=0) (e : ∀ n,childPos L r n=p)
    (x y : EndUniversalSeen L f r) :
    endUniversalSeenRel x y ↔
    RosterEq (fun u v : EndUniversalSeen L f r×ℕ =>
      endUniversalSeenRel (endUniversalSeenChildAt L f u.2 (e u.2) u.1)
        (endUniversalSeenChildAt L f v.2 (e v.2) v.1)) x y := by
  simpa only [endUniversalSeenRel,RosterEq,endUniversalSeenChildAt_value,CoveredRel,endUniversalSeenAsCovered] using
    (coveredSuccCompare L hpos htag e (endUniversalSeenAsCovered L f x) (endUniversalSeenAsCovered L f y))

omit [MeasurableSpace X] in
theorem endUniversalSeenLimitCompare (L : LadderSystem.{u}) (f : X→(FS L a).carrier) {r : Rank a}
    (hl : IsSuccLimit r.1) (x y : EndUniversalSeen L f r) :
    endUniversalSeenRel x y ↔ ∀ n,endUniversalSeenRel (endUniversalSeenChild L f n x)
      (endUniversalSeenChild L f n y) :=
  coveredLimitCompare L hl (endUniversalSeenAsCovered L f x) (endUniversalSeenAsCovered L f y)

theorem endUniversal_readsSeen {γ : Ordinal.{u}} (L : LadderSystem.{u})
    (hc : Countable (Iio a)) (f : X→(FS L a).carrier)
    (old : ∀ (r : Rank a),r.1<γ → NatReads (endUniversalSeenRel (f:=f) (r:=r))) :
    ∀ (r : Rank a), γ ≤ r.1 →
      Reads (endUniversalSeenRel (L := L) (f := f) (r := r)) (FS L (r.1 - γ)) := by
  have wf : WellFounded (fun r s : Rank a => r.1 < s.1) :=
    InvImage.wf Subtype.val wellFounded_lt
  intro r
  induction r using wf.induction with
  | h r ih =>
    intro hr
    have hcR : Countable (Iio (r.1 - γ)) :=
      countableOrdinalDown hc ((Ordinal.sub_le_self _ _).trans r.2.le)
    rcases r with ⟨r, hra⟩
    rcases Ordinal.zero_or_succ_or_isSuccLimit r with rfl | ⟨p,e⟩ | hlim
    · have e : γ = 0 := hr.antisymm zero_le
      subst γ
      rw [Ordinal.sub_self]
      exact ⟨fun x => x.1.2,measurable_snd.comp measurable_subtype_coe,fun _ _ => Iff.rfl⟩
    · rw [Order.succ_eq_add_one] at e
      subst r
      let R : Rank a := ⟨p+1,hra⟩
      let P : Rank a := ⟨p,(by simpa only [Order.succ_eq_add_one] using Order.lt_succ p :
        p < p + 1).trans hra⟩
      have ep (n) : childPos L R n = P := Subtype.ext (childSuccRank L p n)
      let get (n) (x : EndUniversalSeen L f R) := endUniversalSeenChildAt L f n (ep n) x
      have hg (n) : Measurable (get n) := endUniversalSeenChildAt_measurable L f n (ep n)
      let read (u : EndUniversalSeen L f R × ℕ) := get u.2 u.1
      have hm : Measurable read := measurable_from_prod_countable_left hg
      let C (u v : EndUniversalSeen L f R × ℕ) := endUniversalSeenRel (read u) (read v)
      have hC (x y : EndUniversalSeen L f R) : endUniversalSeenRel x y ↔ RosterEq C x y :=
        endUniversalSeenSuccCompare L f (zero_le.trans_lt (by simpa only [Order.succ_eq_add_one] using Order.lt_succ p))
          (childSuccTag L p) ep x y
      rcases lt_or_ge p γ with hlt | hge
      · have hγ' : γ = p + 1 := hr.antisymm (by
          simpa only [Order.succ_eq_add_one] using Order.succ_le_of_lt hlt)
        have e' : (p + 1) - γ = 0 := by rw [hγ', Ordinal.sub_self]
        change Reads (endUniversalSeenRel (L := L) (f := f) (r := R)) (FS L ((p + 1)-γ))
        rw [e',fs_zero]
        exact (readsRosterOfNat ((old P hlt).comp read hm)).congr
          (fun x y => (hC x y).symm)
      · have e' : (p + 1) - γ = (p - γ) + 1 := by
          apply Ordinal.sub_eq_of_add_eq
          rw [← add_assoc,Ordinal.add_sub_cancel_of_le hge]
        have hpr : P.1 < R.1 := by simpa only [P,R,Order.succ_eq_add_one] using Order.lt_succ p
        have hP := ih P hpr hge
        let U (A : Code) := Reads (endUniversalSeenRel (L := L) (f := f) (r := R)) A
        have hU : U (Jump (FS L (p-γ))) :=
          (readsRoster (hP.comp read hm)).congr (fun x y => (hC x y).symm)
        change U (FS L ((p+1)-γ))
        rw [e',fs_add_one]
        exact hU
    · let R : Rank a := ⟨r,hra⟩
      have hh (n : ℕ) : Reads
          (fun (x y : EndUniversalSeen L f R) => endUniversalSeenRel (endUniversalSeenChild L f n x) (endUniversalSeenChild L f n y))
          (FS L (r-γ)) := by
        let p := childPos L R n
        have hp : p.1 < R.1 := (children L r).lt hlim.pos n
        have hh : Reads (endUniversalSeenRel (L := L) (f := f) (r := p)) (FS L (r-γ)) := by
          rcases lt_or_ge p.1 γ with hl | hl
          · exact (natReadsCantor (old p hl)).trans
              (by simpa only [fs_zero] using fsMono L _ hcR 0 zero_le)
          · have hf : p.1 - γ ≤ r - γ :=
              Ordinal.sub_le.2 (hp.le.trans (Ordinal.le_add_sub r γ))
            exact (ih p hp hl).trans (fsMono L _ hcR _ hf)
        exact hh.comp (endUniversalSeenChild L f n) (endUniversalSeenChild_measurable L f n)
      exact (readsCountableSame _ (fsAbsorbs L _) _ hh).congr
        (fun x y => (endUniversalSeenLimitCompare L f hlim x y).symm)


theorem endUniversal_readsVisibleRoster {a γ : Ordinal.{u}} (L : LadderSystem.{u})
    (hc : Countable (Iio a)) (f : X→(FS L a).carrier) (mf : Measurable f)
    (old : ∀ (r : Rank a),r.1<γ → NatReads (endUniversalSeenRel (f:=f) (r:=r)))
    (r : Rank a) (hr : γ ≤ r.1) :
    Reads (fun (x y : X) => BankRosterEq L a r.1 (f x) (f y))
      (FS L ((r.1 - γ) + 1)) := by
  obtain ⟨e,he⟩ := exists_surjective_nat (List ℕ)
  let R (u : X × ℕ) : EndUniversalSeen L f r :=
    ⟨(u.1,bankRead L a r.1 (f u.1) (e u.2)),⟨e u.2,(FS L r.1).equiv.refl _⟩⟩
  have hm : Measurable R := by
    apply measurable_from_prod_countable_left
    intro n
    exact (measurable_id.prodMk ((bankRead_measurable L a r.1 (e n)).comp mf)).subtype_mk
  have hf : Reads (fun x y => endUniversalSeenRel (R x) (R y)) (FS L (r.1 - γ)) :=
    (endUniversal_readsSeen L hc f old r hr).comp R hm
  let tag (u : X × ℕ) := bankTag L a r.1 (e u.2)
  have ht : NatReads (fun u v => tag u = tag v) :=
    ⟨tag,(measurable_of_countable (fun n => bankTag L a r.1 (e n))).comp measurable_snd,fun _ _ => Iff.rfl⟩
  have htag0 := natReadsCantor ht
  have htag : Reads (fun u v => tag u = tag v) (FS L (r.1-γ)) :=
    htag0.trans (by simpa only [fs_zero] using fsMono L _ (countableOrdinalDown hc
      ((Ordinal.sub_le_self _ _).trans r.2.le)) 0 zero_le)
  have hboth := readsPair _ (fsAbsorbs L _) _ _ htag hf
  rw [fs_add_one]
  refine (readsRoster hboth).congr fun x y => ?_
  change ((∀ n, ∃ m, BankMatches L a r.1 (f x) (f y) (e n) (e m)) ∧
    (∀ m, ∃ n, BankMatches L a r.1 (f x) (f y) (e n) (e m))) ↔ BankRosterEq L a r.1 (f x) (f y)
  constructor
  · rintro ⟨h,k⟩
    constructor
    · intro p
      obtain ⟨n,rfl⟩ := he p
      obtain ⟨m,hm⟩ := h n
      exact ⟨e m,hm⟩
    · intro q
      obtain ⟨m,rfl⟩ := he q
      obtain ⟨n,hn⟩ := k m
      exact ⟨e n,hn⟩
  · rintro ⟨h,k⟩
    constructor
    · intro n
      obtain ⟨q,hq⟩ := h (e n)
      obtain ⟨m,rfl⟩ := he q
      exact ⟨m,hq⟩
    · intro m
      obtain ⟨p,hp⟩ := k (e m)
      obtain ⟨n,rfl⟩ := he p
      exact ⟨n,hp⟩



def endUniversalRosterSetoid (L : LadderSystem.{u}) (f : X→(FS L a).carrier) (r : Rank a) : Setoid X :=
  ⟨fun x y=>BankRosterEq L a r.1 (f x) (f y),
    (bankRosterEquiv L a r.1).comap f⟩

/-- Countable visibility refers to actual roster classes, not
to countably many parameters or to a measurable representative
chosen on the entire quotient. -/
def EndUniversalVisibleBelow (L : LadderSystem.{u}) (f : X→(FS L a).carrier) (γ : Ordinal.{u}) : Prop :=
  ∀ (r : Rank a), r.1<γ → Countable (Quotient (endUniversalRosterSetoid L f r))

omit [MeasurableSpace X] in
theorem endUniversal_visibleRosterRepresentatives [Nonempty X]
    (L : LadderSystem.{u}) (f : X→(FS L a).carrier) {r : Rank a}
    (h : Countable (Quotient (endUniversalRosterSetoid L f r))) :
    ∃ l : ℕ→X,∀ x,∃ n,BankRosterEq L a r.1 (f x) (f (l n)) := by
  let K := endUniversalRosterSetoid L f r
  let _ : Countable (Quotient K) := h
  let _ : Nonempty (Quotient K) := ⟨Quotient.mk K (Classical.choice ‹Nonempty X›)⟩
  obtain ⟨l,hl⟩ := exists_surjective_nat (Quotient K)
  refine ⟨fun n=>Quotient.out (l n),fun x=>?_⟩
  obtain ⟨n,hn⟩ := hl (Quotient.mk K x)
  exact ⟨n,Quotient.exact (hn.symm.trans (Quotient.out_eq (l n)).symm)⟩

theorem endUniversal_natReadsVisibleRoster [Nonempty X]
    (L : LadderSystem.{u}) (f : X→(FS L a).carrier) (mf : Measurable f) {r : Rank a}
    (h : Countable (Quotient (endUniversalRosterSetoid L f r))) :
    NatReads (fun x y=>BankRosterEq L a r.1 (f x) (f y)) := by
  obtain ⟨l,hl⟩ := endUniversal_visibleRosterRepresentatives L f h
  let C : Code := ⟨(FS L a).carrier,inferInstance,BankRosterEq L a r.1,
    bankRosterEquiv L a r.1,(FS L a).point⟩
  exact dictionaryRead (A:=C) f mf (bankRosterBorel L a r.1) (f∘l) hl

theorem endUniversal_oldVertexDictionary [Nonempty X]
    (L : LadderSystem.{u}) (f : X→(FS L a).carrier) {r : Rank a}
    (h : Countable (Quotient (endUniversalRosterSetoid L f r))) :
    NatReads (endUniversalSeenRel (f:=f) (r:=r)) := by
  obtain ⟨l,hl⟩ := endUniversal_visibleRosterRepresentatives L f h
  obtain ⟨e,he⟩ := exists_surjective_nat (ℕ×List ℕ)
  let v (x : EndUniversalSeen L f r) := x.val.2
  let d (n : ℕ) := bankRead L a r.1 (f (l (e n).1)) (e n).2
  refine dictionaryRead v (measurable_snd.comp measurable_subtype_coe) (fsBorel L r.1) d ?_
  intro x
  obtain ⟨p,hp⟩ := x.property
  obtain ⟨n,hn⟩ := hl x.val.1
  obtain ⟨q,_,hq⟩ := hn.1 p
  obtain ⟨k,hk⟩ := he (n,q)
  exact ⟨k,show (FS L r.1).rel (v x) (d k) from by
    have hh := (FS L r.1).equiv.trans hp hq
    simpa only [d,hk] using hh⟩

/-- Uniform actual upper bound across all visible old prefixes.
The old roster readings and the recursive tail stay jointly Borel
even if the family of prefixes itself is not countable. At the
endpoint γ=a the same code gives smoothness rather than a single class. -/
theorem endUniversal_visible_prefix_upper [Nonempty X]
    (L : LadderSystem.{u}) (hc : Countable (Iio a)) (ha : 0<a)
    (f : X→(FS L a).carrier) (mf : Measurable f) (γ : Ordinal.{u})
    (visible : EndUniversalVisibleBelow L f γ) :
    Reads (fun x y=>(FS L a).rel (f x) (f y)) (FS L (a-γ)) := by
  let _ : Countable (Rank a) := hc
  have hD : Countable (Iio (a-γ)) := countableOrdinalDown hc (Ordinal.sub_le_self _ _)
  have old (r : Rank a) (hr : r.1<γ) := endUniversal_oldVertexDictionary L f (visible r hr)
  have per (r : Rank a) : Reads (fun x y=>BankRosterEq L a r.1 (f x) (f y)) (FS L (a-γ)) := by
    rcases lt_or_ge r.1 γ with hlt | hge
    · exact (natReadsCantor (endUniversal_natReadsVisibleRoster L f mf (visible r hlt))).trans
        (by simpa only [fs_zero] using fsMono L _ hD 0 zero_le)
    · exact (endUniversal_readsVisibleRoster L hc f mf old r hge).trans
        (fsMono L _ hD _ (ordinalIntervalSuccLe hge r.2))
  exact (readsCountableSame _ (fsAbsorbs L _) _ per).congr (fun x y=>by
    rw [← bankPrefix_top ha]
    exact ⟨fun h r hr=>h r,fun h r=>h r r.2⟩)

#print axioms endUniversal_visible_prefix_upper

#print axioms endUniversal_readsSeen
#print axioms endUniversalSeenSuccCompare
#print axioms endUniversalSeenLimitCompare
end
end InvariantsUniversality.Chapter18
