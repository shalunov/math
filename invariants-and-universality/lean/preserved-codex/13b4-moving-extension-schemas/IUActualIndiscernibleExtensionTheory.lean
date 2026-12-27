import IUActualIndiscernibleForcingTrack

/-! Compute the ordinal-query theory for a sequence of elementary
initial structures in a single sufficiently long member of the sequence. -/

noncomputable section
namespace IU.CardinalFoundation.IndiscernibleClub
open FirstOrder FirstOrder.Language Relative Mark Inside
universe u

def sectionTheory (A X M : ZFSet.{u}) (β : Ordinal.{u}) :=
  ZFSet.sep (fun z => ∃ q : Query β, testCode β q.asTest = z ∧
    ∃ f : Fin q.n → Ordinal.{u}, StrictMono f ∧ (∀ i, (f i).toZFSet ∈ M) ∧
    ∃ v : Fin q.m → ↥X, (∀ j, (v j).val = q.input f j) ∧
      @Formula.Realize language _ (structureOn A X) _ q.φ v) (testUniverse β)

variable {κ : Cardinal.{u}} {A X : ZFSet.{u}} {β : Ordinal.{u}} {C : Set Ordinal.{u}}

theorem queryRow {b : Ordinal.{u}} (q : Query β) (hβ : β < b)
    (present : ∀ i : Ordinal.{u}, i < b → i.toZFSet ∈ X)
    (f : Fin q.n → Ordinal.{u}) (hf : ∀ i, f i < b) :
    ∃ v : Fin q.m → ↥X, ∀ j, (v j).val = q.input f j := by
  have aux (j) : q.input f j ∈ X := by
    unfold Query.input
    apply present
    cases q.arg j with
    | inl i => exact hf i
    | inr i =>
      have hi := i.toOrd.property.trans_eq (Order.succ_eq_add_one β).symm
      exact (Order.lt_succ_iff.mp hi).trans_lt hβ
  exact ⟨fun j => ⟨_,aux j⟩,fun j => rfl⟩

/-- Only the witnessed lower structures are used. The ordinate a fixes the
parameters and the single b works simultaneously for all finite arities. -/
theorem section_read (hκ : κ.IsInaccessible) (hc : Club κ C)
    (ord : ∀ i : Ordinal.{u}, i < κ.ord → i.toZFSet ∈ X)
    (stage : Ordinal.{u} → ZFSet.{u} → Prop)
    (stages : ∀ i ∈ C, ∃ Y ∈ V κ, stage i Y ∧ (∀ j : Ordinal.{u}, j < i → j.toZFSet ∈ Y) ∧
      Elementary A Y A X ∧ TailOver A X Y C i)
    (hβ : β < κ.ord) :
    ordinalTheory κ A X β ∈ V κ ∧
    ∃ a ∈ C, β < a ∧ ∃ b ∈ C, a < b ∧
      ∃ Y ∈ V κ, stage b Y ∧ (∀ j : Ordinal.{u}, j < b → j.toZFSet ∈ Y) ∧
        Elementary A Y A X ∧ TailOver A X Y C b ∧
        ∃ M ∈ V κ, (∀ i : Ordinal.{u}, i.toZFSet ∈ M ↔ i < b ∧ i ∈ C ∧ a < i) ∧
          (∀ n : ℕ, ∃ f : Fin n → Ordinal.{u}, StrictMono f ∧ ∀ i, (f i).toZFSet ∈ M) ∧
          ordinalTheory κ A X β = sectionTheory A Y M β ∧
          ∀ q : Query β, ∀ (f : Fin q.n → Ordinal.{u}), StrictMono f →
            (∀ i, (f i).toZFSet ∈ M) → ∀ v : Fin q.m → ↥Y, (∀ j, (v j).val = q.input f j) →
            (testCode β q.asTest ∈ ordinalTheory κ A X β ↔
              @Formula.Realize language _ (structureOn A Y) _ q.φ v) := by
  obtain ⟨a,ha,ba⟩ := hc.2.1 _ hβ
  obtain ⟨Z,_,_,oz,_,tail⟩ := stages a ha
  have high := hc.above (hc.1 _ ha)
  obtain ⟨b,⟨hb,ab⟩,long⟩ := high.longCut hκ
  have ab : a < b := ab
  obtain ⟨Y,hy,pin,oy,el,yt⟩ := stages b hb
  obtain ⟨M,hm,spec⟩ := bounded_part (C ∩ Set.Ioi a) (hc.1 _ hb)
  have many (n : ℕ) : ∃ f : Fin n → Ordinal.{u}, StrictMono f ∧ ∀ i, (f i).toZFSet ∈ M := by
    obtain ⟨f,hf,cf⟩ := long n
    exact ⟨f,hf,fun i => (spec _).mpr ⟨(cf i).2,(cf i).1⟩⟩
  let := structureOn A X
  let := structureOn A Y
  have read (q : Query β) (f : Fin q.n → Ordinal.{u}) (hf : StrictMono f)
      (cf : ∀ i, (f i).toZFSet ∈ M) (v : Fin q.m → ↥Y)
      (hv : ∀ j, (v j).val = q.input f j) : q.full κ A X ↔ q.φ.Realize v := by
    have compare (g : Fin q.n → Ordinal.{u}) (hg : StrictMono g)
        (cg : ∀ i, g i ∈ C ∩ Set.Ioi a) (w : Fin q.m → ↥X)
        (hw : ∀ j, (w j).val = q.input g j) : q.φ.Realize v ↔ q.φ.Realize w := by
      refine (el.choose_spec _ v).symm.trans (tail f g hf hg
        (fun i => ⟨((spec _).mp (cf i)).2.1, le_of_lt ((spec _).mp (cf i)).2.2⟩)
        (fun i => ⟨(cg i).1,le_of_lt (cg i).2⟩) q.φ _ w ?_)
      intro j
      have ev : ((inclusion el.choose ∘ v) j).val = q.input f j := hv j
      have ew := hw j
      unfold Query.input at ev ew
      cases t : q.arg j with
      | inl i =>
        rw [t] at ev ew
        exact .inr ⟨i,ev,ew⟩
      | inr i =>
        rw [t] at ev ew
        have hi := i.toOrd.property.trans_eq (Order.succ_eq_add_one β).symm
        exact .inl ⟨Subtype.ext (ev.trans ew.symm),
          ev.symm ▸ oz _ ((Order.lt_succ_iff.mp hi).trans_lt ba)⟩
    constructor
    · rintro ⟨D,hd,get⟩
      obtain ⟨g,hg,cg⟩ := (Club.inter hκ hd high).tuple hκ q.n
      obtain ⟨w,hw⟩ := queryRow q hβ ord g (fun i => hd.1 _ (cg i).1)
      exact (compare g hg (fun i => (cg i).2) w hw).mpr (get g hg (fun i => (cg i).1) w hw)
    · exact fun t => ⟨_,high,fun g hg cg w hw => (compare g hg cg w hw).mp t⟩
  refine ⟨ordinalTheory_mem _ _ hκ hβ,a,ha,ba,b,hb,ab,Y,hy,pin,oy,el,yt,M,hm,spec,many,?_,
    fun q f hf cf v hv => (ordinalTheory_read _ _ q).trans (read q f hf cf v hv)⟩
  apply ZFSet.ext
  intro z
  rw [ordinalTheory,sectionTheory,ZFSet.mem_sep,ZFSet.mem_sep]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨q,t,r⟩
    obtain ⟨f,hf,cf⟩ := many q.n
    obtain ⟨v,hv⟩ := queryRow q (ba.trans ab) oy f (fun i => ((spec _).mp (cf i)).1)
    exact ⟨q,t,f,hf,cf,v,hv,(read q f hf cf v hv).mp r⟩
  · rintro ⟨q,t,f,hf,cf,v,hv,r⟩
    exact ⟨q,t,(read q f hf cf v hv).mpr r⟩

end IU.CardinalFoundation.IndiscernibleClub
