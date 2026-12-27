import IUActualIndiscernibleExtensionTheory

/-!
# The ground track and the corresponding elementary generic extensions

The generic is arbitrary over the one selected ground. Each stage uses
the original carrier and order. The marked filter and the value of the
given name are both present at every cut. The last computation concerns
the ordinal theory of the extension with that value as predicate.
-/

noncomputable section
namespace IU.CardinalFoundation
open FirstOrder FirstOrder.Language IUActualGroundForcing Relative Relative.Internal
open Inside Presentation IndiscernibleClub

universe u
namespace Relative.Internal.Forcing

variable {W : World.{u}} (P : InternalForcing W.X) (G : Set P.Conditions)

def AtCut (a : Ordinal.{u}) (Y : ZFSet.{u}) : Prop :=
  ∃ (c : P.carrier ∈ W.level W.A a) (o : P.orderCode ∈ W.level W.A a),
    Y = extension (rebase P (W.H.transitive W.A a) c o) G

theorem generic_small (a : Ordinal.{u}) (ha : a < W.κ.ord)
    (c : P.carrier ∈ W.level W.A a) (o : P.orderCode ∈ W.level W.A a) :
    extension (rebase P (W.H.transitive W.A a) c o) G ∈ V W.κ := by
  apply ZFSet.mem_vonNeumann.mpr
  refine lt_of_le_of_lt (ZFSet.rank_le_iff.mpr ?_) ha
  intro z hz
  obtain ⟨y,hy,_,rfl⟩ := (cut_names P _ c o G z).mp hz
  exact (val_rank P G y).trans_lt ((ZFSet.rank_lt_of_mem hy).trans_eq (W.H.rank_eq _ _))

/-- The same chosen earlier ground yields the lower forcing formula,
elementarity, all ordinals, and the full tail with arbitrary earlier
extension parameters. -/
theorem forcing_cut (hG : Generic P G) (t : W.X) (name : HereditaryName P t.val)
    {C : Set Ordinal.{u}} (hc : Club W.κ C) {a : Ordinal.{u}} (ha : a ∈ C)
    (c : P.carrier ∈ W.level W.A a) (o : P.orderCode ∈ W.level W.A a)
    (ht : t.val ∈ W.level W.A a) (el : Elementary W.A (W.level W.A a) W.A W.X)
    (tail : TailOver W.A W.X (W.level W.A a) C a) :
    let Q := rebase P (W.H.transitive W.A a) c o
    Generic Q G ∧ HereditaryName Q t.val ∧
    val Q G t.val = val P G t.val ∧ filterSet P G ∈ extension Q G ∧
    val P G t.val ∈ extension Q G ∧ extension Q G ∈ V W.κ ∧
    (∀ i : Ordinal.{u}, i.toZFSet ∈ extension Q G ↔ i < a) ∧
    Elementary (val P G t.val) (extension Q G) (val P G t.val) (extension P G) ∧
    TailOver (val P G t.val) (extension P G) (extension Q G) C a ∧
    ∀ {m : ℕ} (φ : language.Formula (Fin m)) (v : Fin m → ↥(W.level W.A a))
      (u : Fin m → ↥(extension Q G)), (∀ i, (u i).val = val Q G (v i).val) →
      (@Formula.Realize language _ (structureOn (val Q G t.val) (extension Q G)) _ φ u ↔
        ∃ p ∈ G, @Formula.Realize language _ (structureOn W.A (W.level W.A a)) _
          (forcingFormula.{u} φ)
          (Fin.cons ⟨p.val,(W.H.transitive W.A a).mem_trans p.property c⟩
            (tuple ⟨_,c⟩ ⟨_,o⟩ ⟨_,ht⟩ v default))) := by
  let tr := W.H.transitive W.A a
  refine ⟨generic_down P tr c o G el.choose hG,(name_rebase P tr c o _).mpr name,
    val_rebase P tr c o G _,?_,?_,generic_small P G a (hc.1 _ ha) c o,
    extension_ordinals P G tr c o el hG rfl,generic_elementary P G tr c o el hG t ht,
    generic_tail P G hG t tr c o el ht hc.1 tail,
    fun φ v u hu => cut_truth P G tr c o el hG t ht φ v u hu⟩
  · exact (cut_names P tr c o G _).mpr ⟨_,filter_below P c el,hereditary_genericName P,
      (val_genericName P G hG.nonempty).symm⟩
  · exact (cut_names P tr c o G _).mpr ⟨_,ht,name,rfl⟩

/-- A theory of the actual extension, read on one bounded initial segment
for a fixed ordinal bound. The witness Y is tied to b by AtCut. -/
def ComputedAt (A : ZFSet.{u}) (C : Set Ordinal.{u}) (β : Ordinal.{u}) :=
  ordinalTheory W.κ A (extension P G) β ∈ V W.κ ∧
  ∃ a ∈ C, β < a ∧ ∃ b ∈ C, a < b ∧
    ∃ Y ∈ V W.κ, AtCut P G b Y ∧ (∀ j : Ordinal.{u}, j < b → j.toZFSet ∈ Y) ∧
      Elementary A Y A (extension P G) ∧ TailOver A (extension P G) Y C b ∧
      ∃ M ∈ V W.κ, (∀ i : Ordinal.{u}, i.toZFSet ∈ M ↔ i < b ∧ i ∈ C ∧ a < i) ∧
        (∀ n : ℕ, ∃ f : Fin n → Ordinal.{u}, StrictMono f ∧ ∀ i, (f i).toZFSet ∈ M) ∧
        ordinalTheory W.κ A (extension P G) β = sectionTheory A Y M β ∧
        ∀ q : Query β, ∀ (f : Fin q.n → Ordinal.{u}), StrictMono f →
          (∀ i, (f i).toZFSet ∈ M) → ∀ v : Fin q.m → ↥Y, (∀ j, (v j).val = q.input f j) →
          (testCode β q.asTest ∈ ordinalTheory W.κ A (extension P G) β ↔
            @Formula.Realize language _ (structureOn A Y) _ q.φ v)

end Relative.Internal.Forcing

open Relative.Internal.Forcing

/-- This is a set-level transfer. The assumptions on κ supply the original
ground cuts. No genericity over Vκ is required. -/
theorem IUActualIndiscernibleForcingTransfer
    {level : ZFSet.{u} → Ordinal.{u} → ZFSet.{u}} {κ : Cardinal.{u}}
    (H : LevelObservation level) (hκ : κ.IsInaccessible)
    (good : ∀ D ⊆ κ.ord.toZFSet, Good level D κ.ord)
    (P : InternalForcing (V κ)) (τ : V κ) (name : HereditaryName P τ.val)
    (γ : Ordinal.{u}) (hγ : γ < κ.ord) :
    ∃ (B : ZFSet.{u}) (δ : Ordinal.{u}) (bd : B ⊆ δ.toZFSet) (sm : δ < κ.ord),
      B ∈ V κ ∧
      (∃ (T : ZFSet.{u}) (d : Ordinal.{u}) (e : d.ToType ≃ ↥T) (r : d.ToType)
          (R : d.ToType → d.ToType → Prop),
        T.IsTransitive ∧ package P τ γ ∈ T ∧
        (∀ Y : ZFSet.{u}, Y.IsTransitive → package P τ γ ∈ Y → T ⊆ Y) ∧
        T ⊆ level B κ.ord ∧ (e r).val = package P τ γ ∧
        (∀ i j, R i j ↔ (e i).val ∈ (e j).val) ∧ B = ordinalTrack R r) ∧
      let W : World := ⟨level,B,κ,δ,H,hκ,good,bd,sm⟩
      ∃ (c : P.carrier ∈ W.X) (o : P.orderCode ∈ W.X) (_ : τ.val ∈ W.X),
      let Q := rebase P W.tr c o
      ∃ C, Club κ C ∧
        (∀ a ∈ C, δ < a ∧ γ < a ∧ package P τ γ ∈ level B a ∧
          Elementary B (level B a) B W.X ∧ TailOver B W.X (level B a) C a) ∧
        ∀ G : Set P.Conditions, Generic Q G → val P G τ.val ⊆ γ.toZFSet →
          let A := val P G τ.val
          A = val Q G τ.val ∧ A ∈ extension Q G ∧ A ∈ V κ ∧
          (∀ a ∈ C, A ∩ a.toZFSet = A) ∧
          (∀ i : Ordinal.{u}, i.toZFSet ∈ extension Q G ↔ i < κ.ord) ∧
          (∀ a ∈ C, ∃ (ca : Q.carrier ∈ level B a) (oa : Q.orderCode ∈ level B a)
              (ta : τ.val ∈ level B a),
            let R := rebase Q (H.transitive B a) ca oa
            Generic R G ∧ HereditaryName R τ.val ∧ val R G τ.val = A ∧
            filterSet Q G ∈ extension R G ∧ A ∈ extension R G ∧
            extension R G ∈ V κ ∧ (∀ i : Ordinal.{u}, i.toZFSet ∈ extension R G ↔ i < a) ∧
            Elementary A (extension R G) A (extension Q G) ∧
            TailOver A (extension Q G) (extension R G) C a ∧
            ∀ {m : ℕ} (φ : language.Formula (Fin m)) (v : Fin m → ↥(level B a))
              (u : Fin m → ↥(extension R G)), (∀ i, (u i).val = val R G (v i).val) →
              (@Formula.Realize language _ (structureOn (val R G τ.val) (extension R G)) _ φ u ↔
                ∃ p ∈ G, @Formula.Realize language _ (structureOn B (level B a)) _
                  (forcingFormula.{u} φ)
                  (Fin.cons ⟨p.val,(H.transitive B a).mem_trans p.property ca⟩
                    (tuple ⟨_,ca⟩ ⟨_,oa⟩ ⟨_,ta⟩ v default)))) ∧
          ∀ β < κ.ord, ComputedAt (W := W) Q G A C β := by
  obtain ⟨B,δ,bd,sm,hB,code,hx,C,hc,cuts⟩ := ground_track H hκ good P τ γ hγ
  let W : World := ⟨level,B,κ,δ,H,hκ,good,bd,sm⟩
  obtain ⟨c,o,ht,_⟩ := unpack P τ γ W.tr hx
  let Q := rebase P W.tr c o
  have hn : HereditaryName Q τ.val := (name_rebase P W.tr c o _).mpr name
  refine ⟨B,δ,bd,sm,hB,code,c,o,ht,C,hc,cuts,?_⟩
  intro G hG bound A
  have hA : A = val Q G τ.val := (val_rebase P W.tr c o G _).symm
  refine ⟨hA,(mem_extension Q G A).mpr ⟨τ.val,ht,hn,hA⟩,
    ZFSet.mem_vonNeumann_of_subset bound (ord_mem hγ),
    fun a ha => ZFSet.inter_eq_left_of_subset (fun _ hy =>
      Ordinal.toZFSet_monotone (cuts a ha).2.1.le (bound hy)),upper_ordinals (W := W) Q G hG,?_⟩
  have cut (a) (ha : a ∈ C) := unpack P τ γ (H.transitive B a) (cuts a ha).2.2.1
  have transfer (a) (ha : a ∈ C) := forcing_cut (W := W) Q G hG ⟨_,ht⟩ hn hc ha
    (cut a ha).1 (cut a ha).2.1 (cut a ha).2.2.1 (cuts a ha).2.2.2.1 (cuts a ha).2.2.2.2
  rw [hA]
  constructor
  · intro a ha
    exact ⟨(cut a ha).1,(cut a ha).2.1,(cut a ha).2.2.1,transfer a ha⟩
  · intro β hβ
    refine section_read hκ hc (fun i => (upper_ordinals (W := W) Q G hG i).mpr)
      (AtCut (W := W) Q G) ?_ hβ
    intro a ha
    obtain ⟨_,_,_,_,_,small,ord,el,tail,_⟩ := transfer a ha
    exact ⟨_,small,⟨(cut a ha).1,(cut a ha).2.1,rfl⟩,fun j => (ord j).mpr,el,tail⟩

end IU.CardinalFoundation
