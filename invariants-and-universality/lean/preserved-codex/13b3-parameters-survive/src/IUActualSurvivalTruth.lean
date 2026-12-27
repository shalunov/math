import IUActualSurvivalTranslate

/-! Generic truth by induction on actual bounded formulas. A negative
decision is absence of a positive witness on the entire cone. -/

noncomputable section
namespace IU.CardinalFoundation.Survival
open FirstOrder FirstOrder.Language Relative Mark IUActualGroundForcing
universe u

open Relative.Internal.Interpretation
variable {W : Arena.{u}} (P : InternalForcing W.X) (S : Schemes W)
  {G : Set P.Conditions} (hg : Generic P G) {R : ZFSet.{u}} (hR : R ∈ W.X)
  {I : Type} {k : ℕ}

theorem below_iff (p : P.Conditions) (F : ZFSet.{u} → Prop) :
    below P.carrier P.orderCode p.val F ↔ ∃ q : P.Conditions, P.le q p ∧ F q.val :=
  ⟨fun ⟨q,hq,h⟩ => ⟨⟨q,hq⟩,h⟩,fun ⟨q,h⟩ => ⟨q.val,q.prop,h⟩⟩

include S hg in
theorem avoid {J : Type} [Finite J] {C O : Fn.{u} J}
    (F : ∀ U : Arena.{u}, Val J U → ZFSet.{u} → Prop)
    (hc : DF C) (ho : DF O)
    (hf : DP (I := J ⊕ Fin 1) (fun U w => F U (w ∘ Sum.inl) (w (.inr 0)).val))
    (v : Val J W) (ec : C W v = P.carrier) (eo : O W v = P.orderCode)
    (abs : ¬ ∃ p ∈ G, F W v p.val) :
    ∃ p ∈ G, ¬ below P.carrier P.orderCode p.val (F W v) := by
  have pos := DF.var.{u} (I := J ⊕ Fin 1) (.inr 0)
  have hb := DP.below hc.up ho.up pos (fun U w => F U (w ∘ Sum.inl))
    (hf.re (Sum.map Sum.inl id))
  obtain ⟨D,hd,test⟩ := S.separate (fun U w q => F U w q ∨ ¬ below (C U w) (O U w) q (F U w))
    (hf.or hb.neg) v P.carrier_mem
  rw [ec,eo] at test
  have sub : D ⊆ P.carrier := fun _ h => ((test _ (P.down hd h)).mp h).1
  have dense (p : P.Conditions) : ∃ q : P.Conditions, P.le q p ∧ q.val ∈ D := by
    by_cases h : below P.carrier P.orderCode p.val (F W v)
    · obtain ⟨q,le,t⟩ := (below_iff P p _).mp h
      exact ⟨q,le,(test _ (P.down P.carrier_mem q.prop)).mpr ⟨q.prop,.inl t⟩⟩
    · exact ⟨p,P.refl p,(test _ (P.down P.carrier_mem p.prop)).mpr ⟨p.prop,.inr h⟩⟩
  obtain ⟨p,hp,h⟩ := hg.meets hd sub dense
  exact ⟨p,hp,(((test _ (P.down hd h)).mp h).2).resolve_left fun t => abs ⟨p,hp,t⟩⟩

include S hR in
theorem force_mono (φ : language.BoundedFormula I k)
    (v : I → ZFSet.{u}) (hv : ∀ i, v i ∈ W.X)
    (b : Fin k → ZFSet.{u}) (hb : ∀ i, b i ∈ W.X) {p q : P.Conditions} (hqp : P.le q p)
    (h : force W.X P.carrier P.orderCode R v φ b p.val) :
    force W.X P.carrier P.orderCode R v φ b q.val := by
  have a (i : I ⊕ Fin k) : Sum.elim v b i ∈ W.X := by
    cases i with
    | inl j => exact hv j
    | inr j => exact hb j
  have neg (F : ZFSet.{u} → Prop) (hn : ¬ below P.carrier P.orderCode p.val F) :
      ¬ below P.carrier P.orderCode q.val F := by
    rw [below_iff P] at hn ⊢
    exact fun ⟨r,l,t⟩ => hn ⟨r,P.trans l hqp,t⟩
  have mem {x y : ZFSet.{u}} (hx : x ∈ W.X) (hy : y ∈ W.X) :
      DecisionFormula.Member W.X P.carrier P.orderCode p.val x y →
        DecisionFormula.Member W.X P.carrier P.orderCode q.val x y := by
    rw [DecisionFormula.member_iff P S.equality p hx hy,DecisionFormula.member_iff P S.equality q hx hy]
    exact atomicForcesMem_mono hqp
  cases φ with
  | falsum => exact h
  | equal s t =>
    rw [force,internalEq_iff P S.equality p (a _) (a _)] at h
    rw [force,internalEq_iff P S.equality q (a _) (a _)]
    exact atomicForcesEq_mono hqp h
  | rel r ts =>
    cases r with
    | mem => exact mem (a (slot (ts 0))) (a (slot (ts 1))) h
    | pred => exact mem (a (slot (ts 0))) hR h
  | imp φ ψ => exact neg _ h
  | all φ => exact neg _ h

abbrev Slots (I : Type) (k : ℕ) := Fin 3 ⊕ (I ⊕ Fin k)

def params (v : I → ZFSet.{u}) (hv : ∀ i, v i ∈ W.X)
    (b : Fin k → ZFSet.{u}) (hb : ∀ i, b i ∈ W.X) (h : R ∈ W.X) : Val (Slots I k) W :=
  Sum.elim ![⟨_,P.carrier_mem⟩,⟨_,P.order_mem⟩,⟨R,h⟩]
    (Sum.elim (fun i => ⟨_,hv i⟩) (fun i => ⟨_,hb i⟩))

def fi (i : I) : Slots I k := .inr (.inl i)
def bi (i : Fin k) : Slots I k := .inr (.inr i)

include S hg hR in
theorem avoid_force [Finite I] (φ : language.BoundedFormula I k)
    (v : I → ZFSet.{u}) (hv : ∀ i, v i ∈ W.X)
    (b : Fin k → ZFSet.{u}) (hb : ∀ i, b i ∈ W.X)
    (h : ¬ ∃ p ∈ G, force W.X P.carrier P.orderCode R v φ b p.val) :
    ∃ p ∈ G, ¬ below P.carrier P.orderCode p.val (force W.X P.carrier P.orderCode R v φ b) := by
  let := Fintype.ofFinite I
  let a := DF.var.{u} (I := Slots I k)
  let c := a (.inl 0)
  let o := a (.inl 1)
  refine avoid P S hg (J := Slots I k) (fun U w => force U.X (w (.inl 0)).val
    (w (.inl 1)).val (w (.inl 2)).val (fun i => (w (fi i)).val) φ
      (fun i => (w (bi i)).val)) c o ?_ (params P v hv b hb hR) rfl rfl h
  exact DP.force φ c.up o.up (a (.inl 2)).up (fun i => (a (fi i)).up)
    (fun i => (a (bi i)).up) (DF.var (I := Slots I k ⊕ Fin 1) (.inr 0))

def bad (M C O R : ZFSet.{u}) (v : I → ZFSet.{u}) (φ : language.BoundedFormula I (k+1))
    (b : Fin k → ZFSet.{u}) (q : ZFSet.{u}) : Prop :=
  counter M C (fun τ => ¬ below C O q (force M C O R v φ (Fin.snoc b τ)))

include S hg hR in
theorem avoid_bad [Finite I] (φ : language.BoundedFormula I (k+1))
    (v : I → ZFSet.{u}) (hv : ∀ i, v i ∈ W.X)
    (b : Fin k → ZFSet.{u}) (hb : ∀ i, b i ∈ W.X)
    (h : ¬ ∃ p ∈ G, bad W.X P.carrier P.orderCode R v φ b p.val) :
    ∃ p ∈ G, force W.X P.carrier P.orderCode R v φ.all b p.val := by
  let := Fintype.ofFinite I
  let a := DF.var.{u} (I := Slots I k)
  let c := a (.inl 0)
  let o := a (.inl 1)
  refine avoid P S hg (J := Slots I k) (fun U w => bad U.X (w (.inl 0)).val
    (w (.inl 1)).val (w (.inl 2)).val (fun i => (w (fi i)).val) φ
      (fun i => (w (bi i)).val)) c o ?_ (params P v hv b hb hR) rfl rfl h
  let f : Slots I k → (Slots I k ⊕ Fin 1) ⊕ Fin 1 := Sum.inl ∘ Sum.inl
  have q := DF.var.{u} (I := Slots I k ⊕ Fin 1) (.inr 0)
  apply DP.counter c.up (fun U w τ => ¬ below (w (.inl (.inl 0))).val
    (w (.inl (.inl 1))).val (w (.inr 0)).val (force U.X (w (.inl (.inl 0))).val
    (w (.inl (.inl 1))).val (w (.inl (.inl 2))).val (fun i => (w (.inl (fi i))).val) φ
    (Fin.snoc (α := fun _ => ZFSet.{u}) (fun i => (w (.inl (bi i))).val) τ)))
  apply DP.neg
  apply DP.below c.up.up o.up.up q.up (fun U w => force U.X (w (f (.inl 0))).val
    (w (f (.inl 1))).val (w (f (.inl 2))).val (fun i => (w (f (fi i))).val) φ
    (Fin.snoc (α := fun _ => ZFSet.{u}) (fun i => (w (f (bi i))).val) (w (.inr 0)).val))
  let J := ((Slots I k ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1
  let g : Slots I k → J := Sum.inl ∘ f
  refine DP.force φ (c.re g) (o.re g) ((a (.inl 2)).re g) (fun i => (a (fi i)).re g)
    ?_ (DF.var (I := J) (.inr 0))
  intro i
  cases i using Fin.lastCases with
  | last =>
    simp only [Fin.snoc_last]
    exact DF.var (I := J) (.inl (.inr 0))
  | cast j =>
    simp only [Fin.snoc_castSucc]
    exact (a (bi j)).re g

include S hg hR in
theorem truth_bd [Finite I] (φ : language.BoundedFormula I k)
    (v : I → ZFSet.{u}) (hv : ∀ i, v i ∈ W.X)
    (w : I → ↥(extension P G)) (hw : ∀ i, (w i).val = val P G (v i))
    (b : Fin k → ZFSet.{u}) (hb : ∀ i, b i ∈ W.X)
    (t : Fin k → ↥(extension P G)) (ht : ∀ i, (t i).val = val P G (b i)) :
    @BoundedFormula.Realize language _ (structureOn (val P G R) (extension P G)) _ _ φ w t ↔
      ∃ p ∈ G, force W.X P.carrier P.orderCode R v φ b p.val := by
  let := structureOn (val P G R) (extension P G)
  induction φ with
  | falsum =>
    simp only [BoundedFormula.Realize,force,and_false,exists_const_iff]
  | @equal k s r =>
    have arg (i : I ⊕ Fin k) : Sum.elim v b i ∈ W.X ∧
        (Sum.elim w t i).val = val P G (Sum.elim v b i) := by
      cases i with
      | inl j => exact ⟨hv j,hw j⟩
      | inr j => exact ⟨hb j,ht j⟩
    simp only [BoundedFormula.Realize,realize_slot,Subtype.ext_iff,
      (arg (slot s)).2,(arg (slot r)).2,force]
    rw [atomic_eq_iff P S.decision hg (arg _).1 (arg _).1]
    exact exists_congr fun p => and_congr_right fun _ =>
      (internalEq_iff P S.equality p (arg _).1 (arg _).1).symm
  | @rel k n r ts =>
    have arg (i : I ⊕ Fin k) : Sum.elim v b i ∈ W.X ∧
        (Sum.elim w t i).val = val P G (Sum.elim v b i) := by
      cases i with
      | inl j => exact ⟨hv j,hw j⟩
      | inr j => exact ⟨hb j,ht j⟩
    have mem {x y : ZFSet.{u}} (hx : x ∈ W.X) (hy : y ∈ W.X) :
        val P G x ∈ val P G y ↔
          ∃ p ∈ G, DecisionFormula.Member W.X P.carrier P.orderCode p.val x y := by
      rw [atomic_mem_iff P S.decision hg hx hy]
      exact exists_congr fun p => and_congr_right fun _ =>
        (DecisionFormula.member_iff P S.equality p hx hy).symm
    cases r with
    | mem =>
      change ((ts 0).realize (Sum.elim w t)).val ∈ ((ts 1).realize (Sum.elim w t)).val ↔ _
      rw [realize_slot,realize_slot,(arg _).2,(arg _).2]
      exact mem (arg _).1 (arg _).1
    | pred =>
      change ((ts 0).realize (Sum.elim w t)).val ∈ val P G R ↔ _
      rw [realize_slot,(arg _).2]
      exact mem (arg _).1 hR
  | imp φ ψ ih jh =>
    rw [BoundedFormula.realize_imp]
    refine (imp_congr (ih b hb t ht) (jh b hb t ht)).trans ?_
    constructor
    · intro h
      by_cases a : ∃ p ∈ G, force W.X P.carrier P.orderCode R v φ b p.val
      · obtain ⟨p,hp,hf⟩ := h a
        refine ⟨p,hp,?_⟩
        rw [force,below_iff P]
        exact fun ⟨q,hq,_,n⟩ => n (force_mono P S hR ψ v hv b hb hq hf)
      · obtain ⟨p,hp,hf⟩ := avoid_force P S hg hR φ v hv b hb a
        exact ⟨p,hp,fun ⟨q,hq,l,f,_⟩ => hf ⟨q,hq,l,f⟩⟩
    · rintro ⟨p,hp,hf⟩ ⟨q,hq,f⟩
      obtain ⟨r,hr,l,m⟩ := hg.directed hp hq
      exact ⟨r,hr,Classical.byContradiction fun n =>
        hf ⟨r.val,r.prop,l,force_mono P S hR φ v hv b hb m f,n⟩⟩
  | @all k φ ih =>
    rw [BoundedFormula.realize_all]
    have step (τ : ZFSet.{u}) (hτ : τ ∈ W.X) (x : ↥(extension P G)) (e : x.val = val P G τ) :
        φ.Realize w (Fin.snoc t x) ↔ ∃ p ∈ G,
          force W.X P.carrier P.orderCode R v φ (Fin.snoc b τ) p.val := by
      apply ih
      · intro j
        cases j using Fin.lastCases with
        | last => simpa using hτ
        | cast i => simpa using hb i
      · intro j
        cases j using Fin.lastCases with
        | last => simpa using e
        | cast i => simpa using ht i
    constructor
    · intro h
      apply avoid_bad P S hg hR φ v hv b hb
      rintro ⟨p,hp,τ,hτ,hn,no⟩
      have hx := (mem_extension P G _).mpr ⟨τ,hτ,name_sound P hn,rfl⟩
      obtain ⟨q,hq,hf⟩ := (step τ hτ ⟨_,hx⟩ rfl).mp (h _)
      obtain ⟨r,_,l,m⟩ := hg.directed hp hq
      apply no
      refine ⟨r.val,r.prop,l,force_mono P S hR φ v hv (Fin.snoc b τ) ?_ m hf⟩
      intro j
      cases j using Fin.lastCases with
      | last => simpa using hτ
      | cast i => simpa using hb i
    · rintro ⟨p,hp,hf⟩ x
      obtain ⟨τ,hτ,hn,e⟩ := (mem_extension P G _).mp x.prop
      apply (step τ hτ x e).mpr
      by_contra h
      have hb' (j : Fin (k+1)) : (Fin.snoc (α := fun _ => ZFSet.{u}) b τ) j ∈ W.X := by
        cases j using Fin.lastCases with
        | last => simpa using hτ
        | cast i => simpa using hb i
      obtain ⟨q,hq,no⟩ := avoid_force P S hg hR φ v hv (Fin.snoc b τ) hb' h
      obtain ⟨r,_,l,m⟩ := hg.directed hp hq
      apply hf
      refine ⟨r.val,r.prop,l,τ,hτ,(name_iff P S S.check hτ).mpr hn,?_⟩
      rw [below_iff P] at no ⊢
      exact fun ⟨s,le,t⟩ => no ⟨s,P.trans le m,t⟩

include S hg hR in
theorem truth [Finite I] (φ : language.Formula I)
    (v : I → ZFSet.{u}) (hv : ∀ i, v i ∈ W.X)
    (w : I → ↥(extension P G)) (hw : ∀ i, (w i).val = val P G (v i)) :
    @Formula.Realize language _ (structureOn (val P G R) (extension P G)) _ φ w ↔
      ∃ p ∈ G, force W.X P.carrier P.orderCode R v φ Fin.elim0 p.val :=
  truth_bd P S hg hR φ v hv w hw Fin.elim0 (fun i => i.elim0) _ (fun i => i.elim0)

end IU.CardinalFoundation.Survival
