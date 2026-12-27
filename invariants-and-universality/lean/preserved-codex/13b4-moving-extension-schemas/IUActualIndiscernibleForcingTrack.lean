import IUActualIndiscernibleMovingTruth
import IUActualIndiscernibleGenericTail

/-!
# A single ground code for the forcing, order, name and ordinal

Use Vκ only to bound and code the four objects. Genericity will be
required over the decoded relative ground, never over the ambient Vκ.
-/

noncomputable section
namespace IU.CardinalFoundation.Relative.Internal.Forcing
open FirstOrder FirstOrder.Language IUActualGroundForcing Mark IndiscernibleClub
open IndiscernibleTerms Inside Presentation
universe u
attribute [local instance] structureOnX

section Filter
variable {W : World.{u}} (P : InternalForcing W.X)
    {Y : ZFSet.{u}} (c : P.carrier ∈ Y) (elem : Elementary W.A Y W.A W.X)

include c elem in
theorem filter_below : genericName P ∈ Y := by
  have x := DF.var.{u} (I := Fin 2) 0
  have d := DF.var.{u} (I := Fin 2) 1
  have z := DF.var.{u} (I := Fin 2 ⊕ Fin 1) (.inr 0)
  have p := DF.var.{u} (I := (Fin 2 ⊕ Fin 1) ⊕ Fin 1) (.inr 0)
  have b := DF.var.{u} (I := ((Fin 2 ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) (.inr 0)
  obtain ⟨φ,hφ⟩ := ((z.mem x.up).iff
    (((p.mem d.up.up).and (((check_def d.up.up.up p.up b).and
      (z.up.up.eq (b.pair p.up))).ex)).ex)).all
  let C : W.X := ⟨_,P.carrier_mem⟩
  have spec (y : W.X) : φ.Realize (Fin.cons y ![C]) ↔ y.val = genericName P := by
    refine (hφ W _).trans ?_
    change (∀ z : W.X, z.val ∈ y.val ↔ ∃ p : W.X, p.val ∈ P.carrier ∧
      ∃ b : W.X, IsCheck W.X P.carrier p.val b.val ∧ z.val = ZFSet.pair b.val p.val) ↔ _
    have test (z : W.X) : (∃ p : W.X, p.val ∈ P.carrier ∧
        ∃ b : W.X, IsCheck W.X P.carrier p.val b.val ∧ z.val = ZFSet.pair b.val p.val) ↔
        z.val ∈ genericName P := by
      rw [mem_genericName]
      constructor
      · rintro ⟨p,hp,b,hb,e⟩
        rw [(check_iff W P p.property).mp hb] at e
        exact ⟨p.val,hp,e⟩
      · rintro ⟨p,hp,e⟩
        have hm := P.down P.carrier_mem hp
        exact ⟨⟨_,hm⟩,hp,⟨_,checkName_mem P W.groundChecks hm⟩,(check_iff W P hm).mpr rfl,e⟩
    constructor
    · intro h
      apply ZFSet.ext
      intro a
      have aux (ha : a ∈ W.X) := (h ⟨a,ha⟩).trans (test _)
      exact ⟨fun hy => (aux (W.tr.mem_trans hy y.property)).mp hy,
        fun hz => (aux (W.tr.mem_trans hz (genericName_mem P W.groundChecks))).mpr hz⟩
    · intro eq z
      rw [eq,test z]
  obtain ⟨y,hy,h⟩ := Schemas.witness elem φ ![C] (fun i => by rw [Fin.eq_zero i]; exact c)
    ⟨⟨_,genericName_mem P W.groundChecks⟩,(spec _).mpr rfl⟩
  exact (spec y).mp h ▸ hy

end Filter

section Code
variable {κ : Cardinal.{u}} {level : ZFSet.{u} → Ordinal.{u} → ZFSet.{u}}
    (H : LevelObservation level) (hκ : κ.IsInaccessible)
    (good : ∀ D ⊆ κ.ord.toZFSet, Good level D κ.ord)
    (P : InternalForcing (V κ)) (τ : V κ) (γ : Ordinal.{u})

def package := ZFSet.pair P.carrier (ZFSet.pair P.orderCode (ZFSet.pair τ.val γ.toZFSet))

theorem unpack {Y : ZFSet.{u}} (tr : Y.IsTransitive) (h : package P τ γ ∈ Y) :
    P.carrier ∈ Y ∧ P.orderCode ∈ Y ∧ τ.val ∈ Y ∧ γ.toZFSet ∈ Y := by
  have coords {a b : ZFSet.{u}} (m : ZFSet.pair a b ∈ Y) : a ∈ Y ∧ b ∈ Y := by
    have t : ({a,b} : ZFSet) ∈ Y := tr.mem_trans (ZFSet.mem_pair.mpr (.inr rfl)) m
    exact ⟨tr.mem_trans (ZFSet.mem_pair.mpr (.inl rfl)) t,
      tr.mem_trans (ZFSet.mem_pair.mpr (.inr rfl)) t⟩
  exact ⟨(coords h).1,(coords (coords h).2).1,coords (coords (coords h).2).2⟩

include H hκ good in
theorem ground_track (hγ : γ < κ.ord) :
    ∃ (B : ZFSet.{u}) (δ : Ordinal.{u}) (_ : B ⊆ δ.toZFSet) (_ : δ < κ.ord),
      B ∈ V κ ∧
      (∃ (T : ZFSet.{u}) (d : Ordinal.{u}) (e : d.ToType ≃ ↥T) (r : d.ToType)
          (R : d.ToType → d.ToType → Prop),
        T.IsTransitive ∧ package P τ γ ∈ T ∧
        (∀ Y : ZFSet.{u}, Y.IsTransitive → package P τ γ ∈ Y → T ⊆ Y) ∧
        T ⊆ level B κ.ord ∧ (e r).val = package P τ γ ∧
        (∀ i j, R i j ↔ (e i).val ∈ (e j).val) ∧ B = ordinalTrack R r) ∧
      package P τ γ ∈ level B κ.ord ∧
      ∃ C, Club κ C ∧ ∀ a ∈ C,
        δ < a ∧ γ < a ∧ package P τ γ ∈ level B a ∧
        Elementary B (level B a) B (level B κ.ord) ∧ TailOver B (level B κ.ord) (level B a) C a := by
  have inV : package P τ γ ∈ V κ :=
    Inside.pair_mem hκ P.carrier_mem (Inside.pair_mem hκ P.order_mem
      (Inside.pair_mem hκ τ.property (ord_mem hγ)))
  let x : V κ := ⟨_,inV⟩
  obtain ⟨T,_,ht,hx,mn,d,hd,_,e,r,R,hr,he,B,δ,hδ,hB,eq,_,bd,all,_,_,F,last⟩ :=
    IUActualIndiscernibleMovingTruth H hκ good x
  have sub : T ⊆ level B κ.ord := by
    intro y hy
    obtain ⟨i,h⟩ := e.surjective ⟨y,hy⟩
    exact (show (e i).val = y from congrArg Subtype.val h) ▸ all i
  refine ⟨B,δ,bd,hδ,hB,⟨T,d,e,r,R,ht,hx,mn,sub,hr,he,eq⟩,sub hx,?_⟩
  let := F.interpret
  obtain ⟨E,K,U,laws,_,club,hcuts,_⟩ := last
  refine ⟨jointCuts K x,club,?_⟩
  intro a ha
  have h := hcuts a ha.1
  have t := unpack P τ γ (H.transitive B a) h.2.2.1
  refine ⟨h.1,(H.toZFSet_mem_iff B).mp t.2.2.2,h.2.2.1,fixed_elementary K laws H ha.1,?_⟩
  intro n m f g hf hg cf cg
  exact fixed_tail K laws H hκ ha.1 f g hf hg (fun i => ⟨(cf i).1.1,(cf i).2⟩)
    (fun i => ⟨(cg i).1.1,(cg i).2⟩)

end Code
end IU.CardinalFoundation.Relative.Internal.Forcing
