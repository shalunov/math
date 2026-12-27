import IUActualIndiscernibleGroundNames
import IUActualRelativeInterpretedCut

/-!
# Forcing truth over a relative level

All quantifiers in the translation are over members of the same ground.
Negation uses density and separation there. The existential step quantifies
over genuine hereditary names, with the given name as unary predicate.
-/

noncomputable section
namespace IU.CardinalFoundation.Relative.Internal.Forcing
open IUActualGroundForcing FirstOrder FirstOrder.Language Interpretation
universe u
attribute [local instance] structureOnX
variable {m k : ℕ}

abbrev Event (m k : ℕ) :=
  ∀ W : World.{u}, ↥W.X → ↥W.X → ↥W.X → Val (Fin m) W → Val (Fin k) W → ↥W.X → Prop

def Expressed (f : Event.{u} m k) : Prop :=
  ∀ ⦃I : Type⦄ (c o t : I) (v : Fin m → I) (w : Fin k → I) (p : I),
    DP (I := I) (fun W z => f W (z c) (z o) (z t) (z ∘ v) (z ∘ w) (z p))

def denies (f : Event.{u} m k) : Event.{u} m k :=
  fun W c o t v w p => ∀ q : W.X, q.val ∈ c.val → ZFSet.pair q.val p.val ∈ o.val →
    ¬f W c o t v w q

def both (f g : Event.{u} m k) : Event.{u} m k :=
  fun W c o t v w p => f W c o t v w p ∧ g W c o t v w p

def witness (f : Event.{u} m (k+1)) : Event.{u} m k :=
  fun W c o t v w p => ∃ y : W.X, IsName W.X c.val y.val ∧ f W c o t v (Fin.snoc w y) p

variable {f g : Event.{u} m k}

theorem Expressed.denies (h : Expressed f) : Expressed (denies f) := by
  intro I c o t v w p
  have x := DF.var.{u} (I := I ⊕ Fin 1) (.inr 0)
  have a := DF.var.{u} (I := I)
  have b := h (.inl c) (.inl o) (.inl t) (Sum.inl ∘ v) (Sum.inl ∘ w)
    (Sum.inr (0 : Fin 1))
  exact ((x.mem (a c).up).imp (((x.pair (a p).up).mem (a o).up).imp b.neg)).all

theorem Expressed.both (h : Expressed f) (r : Expressed g) : Expressed (both f g) :=
  fun ⦃_⦄ c o t v w p => (h c o t v w p).and (r c o t v w p)

theorem Expressed.witness {F : Event.{u} m (k+1)} (h : Expressed F) : Expressed (witness F) := by
  intro I c o t v w p
  have x := DF.var.{u} (I := I ⊕ Fin 1) (.inr 0)
  have a := DF.var.{u} (I := I)
  have b := h (I := I ⊕ Fin 1) (.inl c) (.inl o) (.inl t) (Sum.inl ∘ v)
    (Fin.snoc (Sum.inl ∘ w) (Sum.inr 0)) (.inl p)
  apply ((name_def (a c).up x).and b).ex.congr
  intro W z
  refine exists_congr fun y => and_congr_right fun _ => ?_
  have e : Sum.elim z (fun _ : Fin 1 => y) ∘ Fin.snoc (Sum.inl ∘ w) (.inr 0) =
      Fin.snoc (z ∘ w) y := by
    funext i
    cases i using Fin.lastCases with
    | last => simp
    | cast j => simp
  simp only [e]
  rfl

abbrev Place (m k : ℕ) := Fin m ⊕ Fin k

def forces : ∀ {k}, language.BoundedFormula (Fin m) k → Event.{u} m k
  | _, .falsum => fun _ _ _ _ _ _ _ => False
  | _, .equal a b => fun W c o _ v w p =>
    EqFormula.Forced W.X c.val o.val p.val
      (Sum.elim v w (slot a)).val (Sum.elim v w (slot b)).val
  | _, .rel Rel.mem a => fun W c o _ v w p =>
    DecisionFormula.Member W.X c.val o.val p.val
      (Sum.elim v w (slot (a 0))).val (Sum.elim v w (slot (a 1))).val
  | _, .rel Rel.pred a => fun W c o t v w p =>
    DecisionFormula.Member W.X c.val o.val p.val (Sum.elim v w (slot (a 0))).val t.val
  | _, .imp φ ψ => denies (both (forces φ) (denies (forces ψ)))
  | _, .all φ => denies (witness (denies (forces φ)))

theorem express (φ : language.BoundedFormula (Fin m) k) : Expressed (forces.{u} φ) := by
  induction φ with
  | falsum =>
    intro I c _ _ _ _ _
    exact ((DF.var c).eq (DF.var c)).neg.congr (fun _ _ => by simp [forces])
  | equal a b =>
    intro I c o _ v w p
    have d := DF.var.{u} (I := I)
    apply (eq_def (d c) (d o) (d p) (d (Sum.elim v w (slot a)))
      (d (Sum.elim v w (slot b)))).congr
    intro W z
    rw [forces]
    cases slot a <;> cases slot b <;> rfl
  | rel R a =>
    intro I c o t v w p
    have d := DF.var.{u} (I := I)
    cases R with
    | mem =>
      apply (mem_def (d c) (d o) (d p) (d (Sum.elim v w (slot (a 0))))
        (d (Sum.elim v w (slot (a 1))))).congr
      intro W z
      rw [forces]
      cases slot (a 0) <;> cases slot (a 1) <;> rfl
    | pred =>
      apply (mem_def (d c) (d o) (d p) (d (Sum.elim v w (slot (a 0)))) (d t)).congr
      intro W z
      rw [forces]
      cases slot (a 0) <;> rfl
  | imp _ _ h r => exact (h.both r.denies).denies
  | all _ h => exact h.denies.witness.denies

abbrev Params (m k : ℕ) := Fin 3 ⊕ Fin m ⊕ Fin k
abbrev size (m k : ℕ) := Fintype.card (Params m k)
def tuple {M : Type*} (c o t : M) (v : Fin m → M) (w : Fin k → M) : Fin (size m k) → M :=
  Sum.elim ![c,o,t] (Sum.elim v w) ∘ (Fintype.equivFin (Params m k)).symm

theorem expressedFormula (hf : Expressed f) :
    ∃ φ : language.Formula (Fin (size m k + 1)),
      ∀ (W : World.{u}) (c o t : W.X) (v : Val (Fin m) W) (w : Val (Fin k) W) (p : W.X),
      φ.Realize (Fin.cons p (tuple c o t v w)) ↔ f W c o t v w p := by
  let j := Fintype.equivFin (Params m k)
  let l (i : Fin 3) := (j (.inl i)).succ
  let r (i : Fin m) := (j (.inr (.inl i))).succ
  let s (i : Fin k) := (j (.inr (.inr i))).succ
  obtain ⟨φ,h⟩ := hf (l 0) (l 1) (l 2) r s 0
  refine ⟨φ,fun W c o t v w p => (h W _).trans ?_⟩
  simp only [tuple, l,r,s,j,Function.comp_def,Fin.cons_succ,Fin.cons_zero,
    Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr]
  rfl

variable {W : World.{u}} (P : InternalForcing W.X) (G : Set P.Conditions)

def cond (p : P.Conditions) : W.X := ⟨_,P.down P.carrier_mem p.property⟩
def atP (t : W.X) (v : Val (Fin m) W) (w : Val (Fin k) W)
    (f : Event.{u} m k) (p : P.Conditions) :=
  f W ⟨_,P.carrier_mem⟩ ⟨_,P.order_mem⟩ t v w (cond P p)

variable (t : W.X) (v : Val (Fin m) W) (w : Val (Fin k) W)

theorem at_denies (p : P.Conditions) :
    atP P t v w (denies f) p ↔ ∀ q, P.le q p → ¬atP P t v w f q :=
  ⟨fun h q => h (cond P q) q.property,fun h _q hq => h ⟨_,hq⟩⟩

def Stable (P : InternalForcing W.X) (s : P.Conditions → Prop) :=
  ∀ ⦃p q⦄, P.le q p → s p → s q

def Seen (s : P.Conditions → Prop) := ∃ p ∈ G, s p

theorem stable_denies : Stable P (atP P t v w (denies f)) := by
  intro p q h hp
  exact (at_denies P t v w q).mpr fun r hr => (at_denies P t v w p).mp hp r (P.trans hr h)

theorem decide (hG : Generic P G) (hf : Expressed f) (hs : Stable P (atP P t v w f)) :
    Seen P G (atP P t v w (denies f)) ↔ ¬Seen P G (atP P t v w f) := by
  constructor
  · rintro ⟨p,hp,t₁⟩ ⟨q,hq,t₂⟩
    obtain ⟨r,_,rp,rq⟩ := hG.directed hp hq
    exact (at_denies P t v w p).mp t₁ r rp (hs rq t₂)
  intro no
  have hd : Expressed (fun W c o t v w p => f W c o t v w p ∨ denies f W c o t v w p) :=
    fun ⦃_⦄ c o t v w p => (hf c o t v w p).or (hf.denies c o t v w p)
  obtain ⟨φ,hφ⟩ := expressedFormula hd
  let c : W.X := ⟨_,P.carrier_mem⟩
  let o : W.X := ⟨_,P.order_mem⟩
  obtain ⟨s,eq⟩ := W.H.separation W.inc W.good W.bound W.small c (tuple c o t v w) φ
  have spec (p : P.Conditions) : p.val ∈ s.val ↔
      atP P t v w f p ∨ atP P t v w (denies f) p :=
    (eq (cond P p)).trans ((and_iff_right p.property).trans (hφ W c o t v w (cond P p)))
  have sub : s.val ⊆ P.carrier :=
    fun z hz => ((eq ⟨z,W.tr.mem_trans hz s.property⟩).mp hz).1
  have dense (p : P.Conditions) : ∃ q, P.le q p ∧ q.val ∈ s.val := by
    by_cases h : ∃ q, P.le q p ∧ atP P t v w f q
    · obtain ⟨q,hq,tq⟩ := h
      exact ⟨q,hq,(spec q).mpr (.inl tq)⟩
    · exact ⟨p,P.refl p,(spec p).mpr (.inr
        ((at_denies P t v w p).mpr fun q hq tq => h ⟨q,hq,tq⟩))⟩
  obtain ⟨p,hp,t₁⟩ := hG.meets s.property sub dense
  exact ⟨p,hp,((spec p).mp t₁).resolve_left fun tf => no ⟨p,hp,tf⟩⟩

theorem stable (φ : language.BoundedFormula (Fin m) k) :
    Stable P (atP P t v w (forces φ)) := by
  cases φ with
  | falsum => exact fun _ _ _ h => h
  | equal a b =>
    have eq (p) := internalEq_iff P W.groundDecisions.toEqFragment p
      (Sum.elim v w (slot a)).property (Sum.elim v w (slot b)).property
    intro p q h r
    exact (eq q).mpr (atomicForcesEq_mono h ((eq p).mp r))
  | rel R a =>
    cases R with
    | mem =>
      have eq (p) := DecisionFormula.member_iff P W.groundDecisions.toEqFragment p
        (Sum.elim v w (slot (a 0))).property (Sum.elim v w (slot (a 1))).property
      intro p q h r
      exact (eq q).mpr (atomicForcesMem_mono h ((eq p).mp r))
    | pred =>
      have eq (p) := DecisionFormula.member_iff P W.groundDecisions.toEqFragment p
        (Sum.elim v w (slot (a 0))).property t.property
      intro p q h r
      exact (eq q).mpr (atomicForcesMem_mono h ((eq p).mp r))
  | imp φ ψ => exact stable_denies (f := both (forces φ) (denies (forces ψ))) P t v w
  | all φ => exact stable_denies (f := witness (denies (forces φ))) P t v w

theorem meet (hG : Generic P G) (hf : Stable P (atP P t v w f))
    (hg : Stable P (atP P t v w g)) :
    Seen P G (atP P t v w (both f g)) ↔ Seen P G (atP P t v w f) ∧ Seen P G (atP P t v w g) := by
  constructor
  · rintro ⟨p,hp,h,h'⟩
    exact ⟨⟨p,hp,h⟩,⟨p,hp,h'⟩⟩
  · rintro ⟨⟨p,hp,h⟩,⟨q,hq,h'⟩⟩
    obtain ⟨r,hr,rp,rq⟩ := hG.directed hp hq
    exact ⟨r,hr,hf rp h,hg rq h'⟩

theorem imp_seen (hG : Generic P G) (φ ψ : language.BoundedFormula (Fin m) k) :
    Seen P G (atP P t v w (forces (φ.imp ψ))) ↔
      (Seen P G (atP P t v w (forces φ)) → Seen P G (atP P t v w (forces ψ))) := by
  have h := stable P t v w φ
  have d := stable_denies (f := forces ψ) P t v w
  have b : Stable P (atP P t v w (both (forces φ) (denies (forces ψ)))) :=
    fun _ _ l r => ⟨h l r.1,d l r.2⟩
  rw [forces,decide P G t v w hG ((express φ).both (express ψ).denies) b,
    meet P G t v w hG h d,decide P G t v w hG (express ψ) (stable P t v w ψ)]
  exact ⟨fun r l => Classical.byContradiction fun n => r ⟨l,n⟩,fun r h => h.2 (r h.1)⟩

theorem all_seen (hG : Generic P G) (φ : language.BoundedFormula (Fin m) (k+1)) :
    Seen P G (atP P t v w (forces φ.all)) ↔
      ∀ y : W.X, HereditaryName P y.val →
        Seen P G (atP P t v (Fin.snoc w y) (forces φ)) := by
  have st : Stable P (atP P t v w (witness (denies (forces φ)))) := by
    rintro p q l ⟨y,hy,h⟩
    exact ⟨y,hy,stable_denies (f := forces φ) P t v (Fin.snoc w y) l h⟩
  rw [forces,decide P G t v w hG (express φ).denies.witness st]
  have d (y : W.X) := decide P G t v (Fin.snoc w y) hG (express φ)
    (stable P t v (Fin.snoc w y) φ)
  constructor
  · intro no y hy
    apply Classical.byContradiction
    intro h
    obtain ⟨p,hp,r⟩ := (d y).mpr h
    exact no ⟨p,hp,y,(name_iff W P y.property).mpr hy,r⟩
  · rintro yes ⟨p,hp,y,hy,r⟩
    exact (d y).mp ⟨p,hp,r⟩ (yes y ((name_iff W P y.property).mp hy))

theorem eq_seen (hG : Generic P G) (x y : W.X) :
    val P G x.val = val P G y.val ↔ ∃ p ∈ G,
      EqFormula.Forced W.X P.carrier P.orderCode p.val x.val y.val := by
  rw [atomic_eq_iff P W.groundDecisions hG x.property y.property]
  exact exists_congr fun p => and_congr_right fun _ =>
    (internalEq_iff P W.groundDecisions.toEqFragment p x.property y.property).symm

theorem mem_seen (hG : Generic P G) (x y : W.X) :
    val P G x.val ∈ val P G y.val ↔ ∃ p ∈ G,
      DecisionFormula.Member W.X P.carrier P.orderCode p.val x.val y.val := by
  rw [atomic_mem_iff P W.groundDecisions hG x.property y.property]
  exact exists_congr fun p => and_congr_right fun _ =>
    (DecisionFormula.member_iff P W.groundDecisions.toEqFragment p x.property y.property).symm

/-- Full forcing truth, with the unary relation read by the given name.
The extension is the range of evaluations of hereditary ground names. -/
theorem truth (hG : Generic P G) (φ : language.BoundedFormula (Fin m) k)
    (u : Fin m → ↥(extension P G)) (s : Fin k → ↥(extension P G))
    (hu : ∀ i, (u i).val = val P G (v i).val) (hs : ∀ i, (s i).val = val P G (w i).val) :
    @BoundedFormula.Realize language _ (structureOn (val P G t.val) (extension P G)) _ _ φ u s ↔
      Seen P G (atP P t v w (forces φ)) := by
  let := structureOn (val P G t.val) (extension P G)
  induction φ with
  | falsum => exact ⟨False.elim, fun ⟨_,_,h⟩ => h⟩
  | equal a b =>
    have ev (j) : (Sum.elim u s j).val = val P G (Sum.elim v w j).val := by
      cases j with
      | inl i => exact hu i
      | inr i => exact hs i
    change a.realize (Sum.elim u s) = b.realize (Sum.elim u s) ↔ _
    rw [realize_slot,realize_slot,Subtype.ext_iff,ev,ev]
    exact eq_seen P G hG _ _
  | rel R a =>
    have ev (j) : (Sum.elim u s j).val = val P G (Sum.elim v w j).val := by
      cases j with
      | inl i => exact hu i
      | inr i => exact hs i
    cases R with
    | mem =>
      change ((a 0).realize (Sum.elim u s)).val ∈ ((a 1).realize (Sum.elim u s)).val ↔ _
      rw [realize_slot,realize_slot,ev,ev]
      exact mem_seen P G hG _ _
    | pred =>
      change ((a 0).realize (Sum.elim u s)).val ∈ val P G t.val ↔ _
      rw [realize_slot,ev]
      exact mem_seen P G hG _ _
  | imp φ ψ h r =>
    rw [BoundedFormula.realize_imp,imp_seen P G t v w hG φ ψ]
    exact imp_congr (h w s hs) (r w s hs)
  | all φ ih =>
    rw [BoundedFormula.realize_all,all_seen P G t v w hG φ]
    have eq (x : extension P G) (y : W.X) (e : x.val = val P G y.val) :=
      ih (Fin.snoc w y) (Fin.snoc s x) (by
        intro j
        cases j using Fin.lastCases with
        | last => simpa only [Fin.snoc_last] using e
        | cast i => simpa only [Fin.snoc_castSucc] using hs i)
    constructor
    · intro h y hy
      exact (eq ⟨_,(mem_extension P G _).mpr ⟨_,y.property,hy,rfl⟩⟩ y rfl).mp (h _)
    · intro h x
      obtain ⟨y,hy,n,e⟩ := (mem_extension P G _).mp x.property
      exact (eq x ⟨y,hy⟩ e).mpr (h _ n)

end IU.CardinalFoundation.Relative.Internal.Forcing
