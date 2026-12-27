import IUActualIndiscernibleGenericCuts
import IUActualIndiscernibleDecodedCuts

/-!
# Moving the same tuples in generic extensions

An earlier parameter is represented by one name in the earlier ground.
A moving ordinal is represented by its check name, via the definable
ground check graph. The condition is held fixed during every comparison.
-/

noncomputable section
namespace IU.CardinalFoundation.Relative.Internal.Forcing
open FirstOrder FirstOrder.Language IUActualGroundForcing Mark IndiscernibleClub
universe u
attribute [local instance] structureOnX
variable {m n : ℕ}

def slotName (x c a b : ZFSet.{u}) (move : Bool) : Prop :=
  if move then IsCheck x c a b else b = a

def withChecks (move : Fin m → Bool) (φ : language.Formula (Fin m)) : Event.{u} m 0 :=
  fun W c o t v w p => ∃ s : Val (Fin m) W,
    (∀ i, slotName W.X c.val (v i).val (s i).val (move i)) ∧ forces φ W c o t s w p

private theorem each_slot {I : Type} (c : I) (F : Fin m → Pr.{u} I) (h : ∀ i, DP (F i)) :
    DP (I := I) (fun W v => ∀ i, F i W v) := by
  suffices ∀ s : Finset (Fin m), DP (I := I) (fun W v => ∀ i ∈ s, F i W v) by
    simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ((DF.var c).eq (DF.var c)).congr (by simp)
  | @insert i s _ ih =>
    exact ((h i).and ih).congr fun _ _ => by simp

theorem checks_def (move : Fin m → Bool) (φ : language.Formula (Fin m)) :
    Expressed (withChecks.{u} move φ) := by
  intro I c o t v w p
  have d := DF.var.{u} (I := I ⊕ Fin m)
  have spec : DP (I := I ⊕ Fin m) (fun W z =>
      ∀ i, slotName W.X (z (.inl c)).val (z (.inl (v i))).val (z (.inr i)).val (move i)) := by
    apply each_slot (I := I ⊕ Fin m) (.inl c)
      (fun i W z => slotName W.X (z (.inl c)).val (z (.inl (v i))).val (z (.inr i)).val (move i))
    intro i
    cases move i with
    | true => exact check_def (d (.inl c)) (d (.inl (v i))) (d (.inr i))
    | false => exact (d (.inr i)).eq (d (.inl (v i)))
  have read := express.{u} φ (Sum.inl c) (.inl o) (.inl t) Sum.inr (Sum.inl ∘ w) (.inl p)
  exact (spec.and read).exs

variable {W : World.{u}} (P : InternalForcing W.X) (G : Set P.Conditions)
    (hG : Generic P G) (t : W.X)

def select (z : W.X) (move : Bool) : W.X :=
  if move then ⟨_,checkName_mem P W.groundChecks z.property⟩ else z

theorem slot_iff (a b : W.X) (move : Bool) :
    slotName W.X P.carrier a.val b.val move ↔ b = select P a move := by
  cases move with
  | true => rw [Subtype.ext_iff]; exact check_iff W P a.property
  | false => exact Subtype.ext_iff.symm

include hG in
theorem ground_read (φ : language.Formula (Fin m)) (move : Fin m → Bool)
    (u : Fin m → ↥(extension P G)) (v : Val (Fin m) W)
    (h : ∀ j, (u j).val = val P G (select P (v j) (move j)).val) :
    @Formula.Realize language _ (structureOn (val P G t.val) (extension P G)) _ φ u ↔
      ∃ p ∈ G, (expressedFormula (checks_def.{u} move φ)).choose.Realize
        (Fin.cons (cond P p) (tuple ⟨_,P.carrier_mem⟩ ⟨_,P.order_mem⟩ t v default)) := by
  let s (i) := select P (v i) (move i)
  refine (truth P G t s default hG φ u default h (fun i => Fin.elim0 i)).trans ?_
  refine exists_congr fun p => and_congr_right fun _ => ?_
  refine Iff.trans ?_ ((expressedFormula (checks_def.{u} move φ)).choose_spec W _ _ _ _ _ _).symm
  constructor
  · exact fun hp => ⟨s,fun i => (slot_iff P _ _ _).mpr rfl,hp⟩
  · rintro ⟨w,hw,hp⟩
    have eq : w = s := funext fun i => (slot_iff P _ _ _).mp (hw i)
    subst w
    exact hp

variable {Y : ZFSet.{u}} (tr : Y.IsTransitive) (c : P.carrier ∈ Y) (o : P.orderCode ∈ Y)
    (elem : Elementary W.A Y W.A W.X) (ht : t.val ∈ Y)
    {C : Set Ordinal.{u}} {a : Ordinal.{u}}

include elem hG in
theorem lift_slots (bound : ∀ i ∈ C, i < W.κ.ord)
    (f g : Fin n → Ordinal.{u}) (cf : ∀ i, f i ∈ C ∧ a ≤ f i) (cg : ∀ i, g i ∈ C ∧ a ≤ g i)
    (u s : Fin m → ↥(extension P G)) (slots : Slots (extension (rebase P tr c o) G) f g u s) :
    ∃ (move : Fin m → Bool) (v w : Val (Fin m) W), Slots Y f g v w ∧
      (∀ j, (u j).val = val P G (select P (v j) (move j)).val) ∧
      (∀ j, (s j).val = val P G (select P (w j) (move j)).val) := by
  have step (j : Fin m) : ∃ (move : Bool) (v w : W.X),
      ((v = w ∧ v.val ∈ Y) ∨ ∃ i, v.val = (f i).toZFSet ∧ w.val = (g i).toZFSet) ∧
      (u j).val = val P G (select P v move).val ∧
      (s j).val = val P G (select P w move).val := by
    rcases slots j with ⟨eq,mem⟩|⟨i,l,r⟩
    · obtain ⟨y,hy,_,h⟩ := (cut_names P tr c o G _).mp mem
      let z : W.X := ⟨_,elem.choose hy⟩
      exact ⟨false,z,z,.inl ⟨rfl,hy⟩,h,eq ▸ h⟩
    · exact ⟨true,⟨_,W.index_mem (bound _ (cf i).1)⟩,⟨_,W.index_mem (bound _ (cg i).1)⟩,
        .inr ⟨i,rfl,rfl⟩,l.trans (val_checkName P G hG.nonempty _).symm,
        r.trans (val_checkName P G hG.nonempty _).symm⟩
  choose b v w rest using step
  exact ⟨b,v,w,fun i => (rest i).1,fun i => (rest i).2.1,fun i => (rest i).2.2⟩

private theorem tuple_slots {f g : Fin n → Ordinal.{u}} {v w : Val (Fin m) W}
    (slots : Slots Y f g v w) (D E T : W.X) (d : D.val ∈ Y) (e : E.val ∈ Y) (ht : T.val ∈ Y) :
    Slots Y f g (tuple D E T v (default : Fin 0 → ↥W.X))
      (tuple D E T w (default : Fin 0 → ↥W.X)) := by
  intro j
  unfold tuple
  simp only [Function.comp_apply]
  cases (Fintype.equivFin (Params m 0)).symm j with
  | inl i =>
    cases i using Fin.cases with
    | zero => exact .inl ⟨rfl,d⟩
    | succ i =>
      cases i using Fin.cases with
      | zero => exact .inl ⟨rfl,e⟩
      | succ i => rw [Fin.eq_zero i]; exact .inl ⟨rfl,ht⟩
  | inr i =>
    cases i with
    | inl i => exact slots i
    | inr i => exact Fin.elim0 i

include elem hG ht in
theorem generic_tail (bound : ∀ i ∈ C, i < W.κ.ord) (tail : TailOver W.A W.X Y C a) :
    TailOver (val P G t.val) (extension P G) (extension (rebase P tr c o) G) C a := by
  intro n m f g hf hg cf cg φ u s slots
  obtain ⟨move,v,w,vw,hu,hs⟩ := lift_slots P G hG tr c o elem bound f g cf cg u s slots
  refine (ground_read P G hG t φ move u v hu).trans
    (Iff.trans ?_ (ground_read P G hG t φ move s w hs).symm)
  refine exists_congr fun p => and_congr_right fun _ => ?_
  apply tail f g hf hg cf cg
  intro i
  cases i using Fin.cases with
  | zero => exact .inl ⟨rfl,tr.mem_trans p.property c⟩
  | succ i =>
    rw [Fin.cons_succ,Fin.cons_succ]
    exact tuple_slots vw _ _ _ c o ht i

end IU.CardinalFoundation.Relative.Internal.Forcing
