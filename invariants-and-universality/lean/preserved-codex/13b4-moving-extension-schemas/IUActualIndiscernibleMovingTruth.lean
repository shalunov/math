import IUActualIndiscernibleDecodedCuts
import IUActualIndiscernibleClubTheoryResolved

/-!
# The decoded theory on one and the same original cut

No new choice of a bank, club, or valuation for the decoded root.
The set of ordinal queries is computed from one bounded portion of
the joint cuts and actual marked tests on one level.
-/

noncomputable section
namespace IU.CardinalFoundation
open FirstOrder FirstOrder.Language Relative Relative.Internal Mark Inside
open IndiscernibleTerms IndiscernibleClub Presentation
universe u

namespace IndiscernibleClub
variable {κ : Cardinal.{u}} {level : ZFSet.{u} → Ordinal.{u} → ZFSet.{u}}
  {γ β a b : Ordinal.{u}} {A T : ZFSet.{u}} {C : Set Ordinal.{u}}
  (H : LevelObservation level) (hκ : κ.IsInaccessible)
  (x : V κ) (hg : γ < κ.ord) (hA : A ∈ V κ)

/-- The right side uses only the bounded point set M and the given domain D.
No quantifier over clubs or evaluations on the upper level is used. -/
def cutTheory (β : Ordinal.{u}) (M : ZFSet.{u}) {D : ZFSet.{u}} (hd : D ∈ V κ) :=
  ZFSet.sep (fun z => ∃ q : Query β, testCode β q.asTest = z ∧
    ∃ f : Fin q.n → Ordinal.{u}, StrictMono f ∧ (∀ i, (f i).toZFSet ∈ M) ∧
    ∃ v : Fin q.m → ↥D, (∀ j, (v j).val = q.input f j) ∧
      Holds κ (markedFormula hκ) (markedInputs hκ hg hA x hd q.φ v default)) (testUniverse β)

def StageMoves (C : Set Ordinal.{u}) (a : Ordinal.{u}) (Y : ZFSet.{u})
    {D : ZFSet.{u}} (hd : D ∈ V κ) : Prop :=
  ∀ {n m k : ℕ} (f g : Fin n → Ordinal.{u}), StrictMono f → StrictMono g →
    (∀ i, f i ∈ C ∧ a ≤ f i ∧ (f i).toZFSet ∈ D) →
    (∀ i, g i ∈ C ∧ a ≤ g i ∧ (g i).toZFSet ∈ D) →
    ∀ (φ : language.BoundedFormula (Fin m) k) (v w : Fin m → ↥D) (p q : Fin k → ↥D),
    Slots Y f g v w → Slots Y f g p q →
    (@BoundedFormula.Realize language _ (structureOn x.val D) _ _ φ v p ↔
      @BoundedFormula.Realize language _ (structureOn x.val D) _ _ φ w q) ∧
    (Holds κ (markedFormula hκ) (markedInputs hκ hg hA x hd φ v p) ↔
      Holds κ (markedFormula hκ) (markedInputs hκ hg hA x hd φ w q))

variable (hT : T ∈ V κ) (ht : T.IsTransitive) (hx : x.val ∈ T)
    (e : γ.ToType ≃ ↥T) (D : γ.ToType → γ.ToType → Prop)
    (he : ∀ i j, D i j ↔ (e i).val ∈ (e j).val)
    (r : γ.ToType) (hr : (e r).val = x.val) (code : A = ordinalTrack D r)

include hT ht hx he hr code in
theorem marked_move {Y Z : ZFSet.{u}} (hd : Z ∈ V κ)
    (h : TailOver x.val Z Y C a) : StageMoves hκ x hg hA C a Y hd := by
  intro n m k f g hf hgf cf cg φ v w p q hv hp
  have eq := h.blocks f g hf hgf (fun i => ⟨(cf i).1,(cf i).2.1⟩)
    (fun i => ⟨(cg i).1,(cg i).2.1⟩) φ v w p q hv hp
  have read := marked_satisfaction e D he hκ hg hT ht r hx hr hA code x hd φ
  exact ⟨eq,(read v p).trans ((and_congr_right fun _ => eq).trans (read w q).symm)⟩

include H hT ht hx he hr code in
theorem one_cut (hc : Club κ C)
    (elem : ∀ b ∈ C, Elementary x.val (level x.val b) x.val (level x.val κ.ord))
    (tail : ∀ a ∈ C, TailOver x.val (level x.val κ.ord) (level x.val a) C a)
    (hβ : β < κ.ord) :
    ∃ a ∈ C, β < a ∧ ∃ b ∈ C, a < b ∧ ∃ (hd : level x.val b ∈ V κ) (M : V κ),
      (∀ i : Ordinal.{u}, i.toZFSet ∈ M.val ↔ i < b ∧ i ∈ C ∧ a < i) ∧
      (∀ n : ℕ, ∃ f : Fin n → Ordinal.{u}, StrictMono f ∧ ∀ i, (f i).toZFSet ∈ M.val) ∧
      ordinalTheory κ x.val (level x.val κ.ord) β = cutTheory hκ x hg hA β M.val hd ∧
      ∀ q : Query β,
        (q.neg.full κ x.val (level x.val κ.ord) ↔ ¬q.full κ x.val (level x.val κ.ord)) ∧
        ∀ (f : Fin q.n → Ordinal.{u}), StrictMono f → (∀ i, (f i).toZFSet ∈ M.val) →
          ∀ v : Fin q.m → ↥(level x.val b), (∀ j, (v j).val = q.input f j) →
          (testCode β q.asTest ∈ ordinalTheory κ x.val (level x.val κ.ord) β ↔
            Holds κ (markedFormula hκ) (markedInputs hκ hg hA x hd q.φ v default)) := by
  obtain ⟨a,ha,ba⟩ := hc.2.1 _ hβ
  obtain ⟨b,⟨hb,ab⟩,long⟩ := (hc.above (hc.1 _ ha)).longCut hκ
  have ab : a < b := ab
  obtain ⟨M,hM,spec⟩ := bounded_part (C ∩ Set.Ioi a) (hc.1 _ hb)
  have hd : level x.val b ∈ V κ := ZFSet.mem_vonNeumann.mpr ((H.rank_eq _ _).trans_lt (hc.1 _ hb))
  have many (n : ℕ) : ∃ f : Fin n → Ordinal.{u}, StrictMono f ∧ ∀ i, (f i).toZFSet ∈ M := by
    obtain ⟨f,hf,h⟩ := long n
    exact ⟨f,hf,fun i => (spec _).mpr ⟨(h i).2,(h i).1⟩⟩
  obtain ⟨sub,el⟩ := elem b hb
  let := structureOn x.val (level x.val b)
  have truth (q : Query β) (f : Fin q.n → Ordinal.{u}) (hf : StrictMono f)
      (cf : ∀ i, (f i).toZFSet ∈ M)
      (v : Fin q.m → ↥(level x.val b)) (hv : ∀ j, (v j).val = q.input f j) :
      q.full κ x.val (level x.val κ.ord) ↔ q.φ.Realize v := by
    have h (i) := (spec _).mp (cf i)
    exact (Query.onTail H hκ hc ba (hc.1 _ ha) (tail a ha) q f hf
      (fun i => ⟨(h i).2.1,le_of_lt (h i).2.2⟩) (inclusion sub ∘ v) hv).trans (el q.φ v)
  have read (q : Query β) (f : Fin q.n → Ordinal.{u}) (hf : StrictMono f)
      (cf : ∀ i, (f i).toZFSet ∈ M)
      (v : Fin q.m → ↥(level x.val b)) (hv : ∀ j, (v j).val = q.input f j) :
      q.full κ x.val (level x.val κ.ord) ↔
        Holds κ (markedFormula hκ) (markedInputs hκ hg hA x hd q.φ v default) :=
    (truth q f hf cf v hv).trans ((marked_satisfaction e D he hκ hg hT ht r hx hr hA code x
      hd q.φ v default).trans (and_iff_right rfl)).symm
  have someRow (q : Query β) :
      ∃ f : Fin q.n → Ordinal.{u}, StrictMono f ∧ (∀ i, (f i).toZFSet ∈ M) ∧
        ∃ v : Fin q.m → ↥(level x.val b), ∀ j, (v j).val = q.input f j := by
    obtain ⟨f,hf,cf⟩ := many q.n
    exact ⟨f,hf,cf,fun j => ⟨_,q.available H x.val (ba.trans ab) f
      (fun i => ((spec _).mp (cf i)).1) j⟩, fun _ => rfl⟩
  refine ⟨a,ha,ba,b,hb,ab,hd,⟨M,hM⟩,spec,many,?_,?_⟩
  · apply ZFSet.ext
    intro z
    rw [ordinalTheory,cutTheory,ZFSet.mem_sep,ZFSet.mem_sep]
    apply and_congr_right
    intro _
    constructor
    · rintro ⟨q,eq,t⟩
      obtain ⟨f,hf,cf,v,hv⟩ := someRow q
      exact ⟨q,eq,f,hf,cf,v,hv,(read q f hf cf v hv).mp t⟩
    · rintro ⟨q,eq,f,hf,cf,v,hv,t⟩
      exact ⟨q,eq,(read q f hf cf v hv).mpr t⟩
  · intro q
    refine ⟨?_,fun f hf cf v hv => (ordinalTheory_read _ _ q).trans (read q f hf cf v hv)⟩
    obtain ⟨f,hf,cf,v,hv⟩ := someRow q
    exact (truth q.neg f hf cf v hv).trans
      (Formula.realize_not.trans (not_congr (truth q f hf cf v hv).symm))

end IndiscernibleClub

/-- The bank and the early indices are those supplied by ClubTheory for
the original marked code. The additional conclusions concern the literal
predicate x at the same ordinal heights. -/
theorem IUActualIndiscernibleMovingTruth
    {level : ZFSet.{u} → Ordinal.{u} → ZFSet.{u}} {κ : Cardinal.{u}}
    (H : LevelObservation level) (hκ : κ.IsInaccessible)
    (good : ∀ D ⊆ κ.ord.toZFSet, Good level D κ.ord) (x : V κ) :
    ∃ (T : ZFSet.{u}) (_ : T ∈ V κ), T.IsTransitive ∧ x.val ∈ T ∧
      (∀ Y : ZFSet.{u}, Y.IsTransitive → x.val ∈ Y → T ⊆ Y) ∧
      ∃ (γ : Ordinal.{u}) (hg : γ < κ.ord), γ = T.card.ord ∧
      ∃ (e : γ.ToType ≃ ↥T) (r : γ.ToType) (D : γ.ToType → γ.ToType → Prop),
        (e r).val = x.val ∧ (∀ i j, D i j ↔ (e i).val ∈ (e j).val) ∧
      ∃ (A : ZFSet.{u}) (δ : Ordinal.{u}) (_ : δ < κ.ord) (hA : A ∈ V κ),
        A = ordinalTrack D r ∧ δ = tag (γ * γ) γ ∧ A ⊆ δ.toZFSet ∧
        (∀ i, (e i).val ∈ level A κ.ord) ∧
        (∀ y : level A κ.ord, @Formula.Realize language _ (structureOn A (level A κ.ord)) _
          readRoot.{u} ![y] ↔ y.val = x.val) ∧
        (∃ (p : Index.{u} ↪ ↥(level A κ.ord)) (q : Index.{u} ↪ ↥(level x.val κ.ord)),
          EarlyPoints level A δ κ.ord p ∧ (∀ c, (q c).val = (p c).val) ∧
          EarlyPoints level x.val δ κ.ord q ∧
          ∀ c d, let a := (p c).val.rank
            let b := (p d).val.rank
            ∃ hd : level x.val b ∈ V κ,
              StageMoves hκ x hg hA (cutsOf p) a (p c).val hd) ∧
        ∃ F : Selectors A (level A κ.ord), let := F.interpret
          ∃ (E : SourceExpansion skolemLanguage (level A κ.ord) A level)
            (B : Bank skolemLanguage (level A κ.ord) (δ+1).ToType) (U : B.Unary A),
            HullConclusions E B U ∧ B.hull κ.ord = level A κ.ord ∧
            Club κ (jointCuts B x) ∧
            (∀ a ∈ fixedCuts B, δ < a ∧ B.hull a = level A a ∧ x.val ∈ level A a ∧
              level x.val a = level x.val κ.ord ∩ level A a ∧
              Elementary x.val (level x.val a) x.val (level x.val κ.ord) ∧
              TailOver x.val (level x.val κ.ord) (level x.val a) (fixedCuts B) a ∧
              ∀ b ∈ fixedCuts B, a < b →
                ∃ hd : level x.val b ∈ V κ,
                  Elementary x.val (level x.val a) x.val (level x.val b) ∧
                  TailOver x.val (level x.val b) (level x.val a) (fixedCuts B) a ∧
                  StageMoves hκ x hg hA (fixedCuts B) a (level x.val a) hd) ∧
            ∀ β < κ.ord, ordinalTheory κ x.val (level x.val κ.ord) β ∈ V κ ∧
              ∃ a ∈ jointCuts B x, β < a ∧ ∃ b ∈ jointCuts B x, a < b ∧
              ∃ (hd : level x.val b ∈ V κ) (M : V κ),
                (∀ i : Ordinal.{u}, i.toZFSet ∈ M.val ↔ i < b ∧ i ∈ jointCuts B x ∧ a < i) ∧
                (∀ n : ℕ, ∃ f : Fin n → Ordinal.{u}, StrictMono f ∧
                  ∀ i, (f i).toZFSet ∈ M.val) ∧
                ordinalTheory κ x.val (level x.val κ.ord) β = cutTheory hκ x hg hA β M.val hd ∧
                ∀ q : Query β,
                  (q.neg.full κ x.val (level x.val κ.ord) ↔ ¬q.full κ x.val (level x.val κ.ord)) ∧
                  ∀ (f : Fin q.n → Ordinal.{u}), StrictMono f → (∀ i, (f i).toZFSet ∈ M.val) →
                    ∀ v : Fin q.m → ↥(level x.val b), (∀ j, (v j).val = q.input f j) →
                    (testCode β q.asTest ∈ ordinalTheory κ x.val (level x.val κ.ord) β ↔
                      Holds κ (markedFormula hκ) (markedInputs hκ hg hA x hd q.φ v default)) := by
  obtain ⟨T,hT,ht,hx,minT,γ,hg,width,e,r,D,hr,he,_,A,δ,hδ,hAV,code,tagged,hA,
    _,_,_,⟨p,early,_⟩,F,finish⟩ := IUActualIndiscernibleClubTheoryResolved H hκ good x
  let W : World := ⟨level,A,κ,δ,H,hκ,good,hA,hδ⟩
  obtain ⟨all,root⟩ := W.rootInLevel e D r ht he code
  let z : W.X := ⟨x.val,hr ▸ all r⟩
  have read (y : W.X) : @Formula.Realize language _ (structureOn A W.X) _
      readRoot.{u} ![y] ↔ y.val = x.val := (root y).trans (by rw [hr])
  have small {b : Ordinal.{u}} (hb : b < κ.ord) : level x.val b ∈ V κ :=
    ZFSet.mem_vonNeumann.mpr ((H.rank_eq _ _).trans_lt hb)
  refine ⟨T,hT,ht,hx,minT,γ,hg,width,e,r,D,hr,he,A,δ,hδ,hAV,code,tagged,hA,all,read,?_,F,?_⟩
  · obtain ⟨same,eq,points⟩ := W.root_sequence z read early
    refine ⟨p,W.retypePoints x.val p early.ord,early,same,eq,fun c d => ?_⟩
    have hd := small ((ZFSet.rank_lt_of_mem (p d).property).trans_eq (H.rank_eq _ _))
    exact ⟨hd,marked_move hκ x hg hAV hT ht hx e D he r hr code hd ((points c).2.2 d)⟩
  · let := F.interpret
    obtain ⟨E,B,U,laws,_,_,full,club,_,_⟩ := finish
    have cut (a) (ha : a ∈ fixedCuts B) :=
      W.root_elementary z read (ha.choose) (fixed_elementary B laws H ha)
    have tail (a) (ha : a ∈ fixedCuts B) :
        TailOver x.val (level x.val κ.ord) (level x.val a) (fixedCuts B) a := by
      have h : TailOver x.val (level x.val κ.ord) (level A a) (fixedCuts B) a := W.root_tail z read (fixed_tail B laws H hκ ha)
      intro n m f g hf hgf cf cg φ v w slots
      apply h f g hf hgf cf cg φ v w
      intro j
      rcases slots j with ⟨t,hj⟩|t
      · have eq : level x.val a = level x.val κ.ord ∩ level A a := (cut a ha).1
        rw [eq] at hj
        exact .inl ⟨t,(ZFSet.mem_inter.mp hj).2⟩
      · exact .inr t
    refine ⟨E,B,U,laws,full,club,?_,?_⟩
    · intro a ha
      refine ⟨fixed_early B laws H ha,fixed_hull B laws H ha,
        W.root_at_cut z read (fixed_elementary B laws H ha),
        (cut a ha).1,(cut a ha).2,tail a ha,?_⟩
      intro b hb ab
      have h : TailOver x.val (level x.val b) (level x.val a) (fixedCuts B) a := down_tail (cut b hb).2 (tail a ha) (Set.Subset.refl _)
      exact ⟨small hb.choose,down_elementary (cut a ha).2 (cut b hb).2 (H.monotone _ ab.le),
        h,marked_move hκ x hg hAV hT ht hx e D he r hr code _ h⟩
    · intro β hβ
      refine ⟨ordinalTheory_mem _ _ hκ hβ,
        one_cut H hκ x hg hAV hT ht hx e D he r hr code club
          (fun b hb => (cut b hb.1).2) ?_ hβ⟩
      intro a ha n m f g hf hgf cf cg
      exact tail a ha.1 f g hf hgf (fun i => ⟨(cf i).1.1,(cf i).2⟩)
        (fun i => ⟨(cg i).1.1,(cg i).2⟩)

end IU.CardinalFoundation
