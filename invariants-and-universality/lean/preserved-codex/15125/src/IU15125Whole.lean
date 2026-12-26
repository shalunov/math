import IUPrinted15123ActualMixedProfileOrdinaryAndElementaryHostNumbers
import IU15125FMQuot

/-! §15.12.5. The whole equational variety. -/

open scoped Cardinal Classical

namespace InvariantsUniversality.ResidualDetector.Whole

open MixedProfiles
universe u v
noncomputable section

variable {σ : Signature.{v}} {E : Set (Equation σ)}

/-- Isomorphism of algebras in the given signature, including nullaries. -/
def AlgebraIso (σ : Signature.{v}) (G H : Type u) [AlgebraOf σ G] [AlgebraOf σ H] : Prop :=
  ∃ f : Hom σ G H, Function.Bijective f.toFun

section
variable {G H K : Type u} [AlgebraOf σ G] [AlgebraOf σ H] [AlgebraOf σ K]

theorem AlgebraIso.self : AlgebraIso σ G G :=
  ⟨⟨id,fun _ _ => rfl⟩,Function.bijective_id⟩

theorem AlgebraIso.symm (h : AlgebraIso σ G H) : AlgebraIso σ H G := by
  obtain ⟨f,hf⟩ := h
  let e := Equiv.ofBijective f.toFun hf
  refine ⟨⟨e.symm,?_⟩,e.symm.bijective⟩
  intro o a
  apply e.injective
  rw [e.apply_symm_apply]
  exact ((f.preserves o (fun i => e.symm (a i))).trans
    (congrArg (AlgebraOf.eval (σ:=σ) (A:=H) o) (funext (fun i => e.apply_symm_apply (a i))))).symm

theorem AlgebraIso.trans (h : AlgebraIso σ G H) (k : AlgebraIso σ H K) :
    AlgebraIso σ G K := by
  obtain ⟨f,hf⟩ := h
  obtain ⟨g,hg⟩ := k
  exact ⟨BooleanPower.compose g f,hg.comp hf⟩

end

/-- The finite list of possible operation tables. -/
private abbrev Tables (σ : Signature.{v}) (N : ℕ) :=
  Σ n : Fin (N+1), AlgebraOf σ (ULift.{u} (Fin n.val))

private theorem finiteTables (σ : Signature.{v}) [Finite σ.Op] (N : ℕ) :
    Finite (Tables.{u,v} σ N) := by
  have (n : Fin (N+1)) : Finite (AlgebraOf σ (ULift.{u} (Fin n.val))) := by
    apply Finite.of_injective (@AlgebraOf.eval σ (ULift.{u} (Fin n.val)))
    rintro ⟨x⟩ ⟨y⟩ h
    exact congrArg AlgebraOf.mk h
  exact inferInstanceAs (Finite (Σ n : Fin (N+1), AlgebraOf σ (ULift.{u} (Fin n.val))))

private abbrev tableCarrier {N : ℕ} (t : Tables.{u,v} σ N) :=
  ULift.{u} (Fin t.1.val)

private def isTable {N : ℕ} (G : Type u) [a : AlgebraOf σ G] (t : Tables.{u,v} σ N) : Prop :=
  @AlgebraIso σ G (tableCarrier t) a t.2

private theorem hasTable {N : ℕ} (G : Type u) [AlgebraOf σ G] [Finite G] (h : Nat.card G ≤ N) :
    ∃ t : Tables.{u,v} σ N, isTable G t := by
  let := Fintype.ofFinite G
  let n : Fin (N+1) := ⟨Fintype.card G,Nat.lt_succ_of_le (by
    simpa only [Nat.card_eq_fintype_card] using h)⟩
  let e : G ≃ ULift.{u} (Fin n.val) := (Fintype.equivFin G).trans Equiv.ulift.symm
  let a : AlgebraOf σ (ULift.{u} (Fin n.val)) :=
    ⟨fun o b => e (AlgebraOf.eval (σ:=σ) o (fun i => e.symm (b i)))⟩
  refine ⟨⟨n,a⟩,⟨e,?_⟩,e.bijective⟩
  intro o b
  exact congrArg e (congrArg (AlgebraOf.eval (σ:=σ) (A:=G) o)
    (funext fun i => (e.symm_apply_apply (b i)).symm))

private theorem isoOfTable {N : ℕ} {G H : Type u} [AlgebraOf σ G] [AlgebraOf σ H]
    {t : Tables.{u,v} σ N} (h : isTable G t) (k : isTable H t) : AlgebraIso σ G H := by
  let : AlgebraOf σ (tableCarrier t) := t.2
  exact AlgebraIso.trans (H:=tableCarrier t) h (AlgebraIso.symm k)

/-- Each item of the roster is an actual nontrivial SI model. -/
structure Factor (E : Set (Equation σ)) where
  Carrier : Type u
  [alg : AlgebraOf σ Carrier]
  model : ModelsEquations E Carrier
  si : SI σ Carrier
  [fin : Finite Carrier]

attribute [instance] Factor.alg Factor.fin

instance (A : Factor.{u,v} E) : Nontrivial A.Carrier := by
  obtain ⟨x,y,h,_⟩ := A.si
  exact ⟨x,y,h⟩

/-- One representative of each isomorphism type, exhaustively and without repeats. -/
structure Roster (E : Set (Equation σ)) where
  m : ℕ
  factors : Fin m → Factor.{u,v} E
  exhaustive : ∀ (G : Type u) [AlgebraOf σ G], ModelsEquations E G → SI σ G →
    ∃ i, AlgebraIso σ G (factors i).Carrier
  irredundant : ∀ i j, AlgebraIso σ (factors i).Carrier (factors j).Carrier → i = j

private def isoSetoid (E : Set (Equation σ)) : Setoid (Factor.{u,v} E) where
  r A B := AlgebraIso σ A.Carrier B.Carrier
  iseqv := ⟨fun _ => AlgebraIso.self,fun h => AlgebraIso.symm h,fun h k => AlgebraIso.trans h k⟩

theorem existsRoster [Finite σ.Op] (h : SmallSI.{u,v} E) : Nonempty (Roster.{u,v} E) := by
  obtain ⟨N,hN⟩ := h
  let := finiteTables.{u,v} σ N
  let Q := Quotient (isoSetoid.{u,v} E)
  have tab (q : Q) : ∃ t : Tables.{u,v} σ N, isTable q.out.Carrier t :=
    hasTable q.out.Carrier (hN _ q.out.model q.out.si).2
  choose code hc using tab
  have : Finite Q := by
    apply Finite.of_injective code
    intro q p he
    have ht := hc q
    rw [he] at ht
    have heq : Quotient.mk (isoSetoid E) q.out = Quotient.mk (isoSetoid E) p.out :=
      Quotient.sound (isoOfTable ht (hc p))
    exact (Quotient.out_eq q).symm.trans (heq.trans (Quotient.out_eq p))
  let := Fintype.ofFinite Q
  let e := Fintype.equivFin Q
  refine ⟨⟨Fintype.card Q,fun i => (e.symm i).out,?_,?_⟩⟩
  · intro G _ hG hsi
    let B : Factor.{u,v} E := { Carrier := G, model := hG, si := hsi, fin := (hN G hG hsi).1 }
    let q : Q := Quotient.mk (isoSetoid E) B
    refine ⟨e q,?_⟩
    rw [e.symm_apply_apply]
    exact Quotient.exact (Quotient.out_eq q).symm
  · intro i j hij
    apply e.symm.injective
    exact (Quotient.out_eq (e.symm i)).symm.trans
      ((Quotient.sound hij).trans (Quotient.out_eq (e.symm j)))

namespace Roster
variable (R : Roster.{u,v} E)

abbrev A (i : Fin R.m) := (R.factors i).Carrier

theorem models (i : Fin R.m) : ModelsEquations E (R.A i) := (R.factors i).model

/-- The separating quotients give a subdirect representation, including surjectivity
of each coordinate and a genuinely nonempty index for every nontrivial guest. -/
def Subdirect (G : Type u) [AlgebraOf σ G] : Prop :=
  ∃ (D : Type u) (_ : Nonempty D) (p : D → Fin R.m) (f : Hom σ G (MixedPower R.A p)),
    Function.Injective f.toFun ∧ ∀ d, Function.Surjective (fun g => f.toFun g d)

theorem subdirect {G : Type u} [AlgebraOf σ G] [Nontrivial G] (hG : ModelsEquations E G) :
    R.Subdirect G := by
  let D := {p : G × G // p.1 ≠ p.2}
  have hn : Nonempty D := by
    obtain ⟨x,y,hxy⟩ := exists_pair_ne G
    exact ⟨⟨(x,y),hxy⟩⟩
  have sep (d : D) : ∃ (i : Fin R.m) (f : Hom σ G (R.A i)),
      Function.Surjective f.toFun ∧ f.toFun d.val.1 ≠ f.toFun d.val.2 := by
    obtain ⟨c,hc,hsi⟩ := separate (σ:=σ) d.property
    obtain ⟨i,f,hf⟩ := R.exhaustive _ (quotient_models hG c) hsi
    refine ⟨i,BooleanPower.compose f c.quotientHom,hf.2.comp c.quotientHom_surjective,?_⟩
    exact fun h => hc ((c.quotientHom_eq_iff _ _).mp (hf.1 h))
  choose p f hs hd using sep
  let e : Hom σ G (MixedPower R.A p) :=
    ⟨fun x d => (f d).toFun x,fun o a => funext fun d => (f d).preserves o a⟩
  refine ⟨D,hn,p,e,?_,hs⟩
  intro x y h
  by_contra hxy
  exact hd ⟨(x,y),hxy⟩ (congrFun h ⟨(x,y),hxy⟩)

theorem nontrivial_mixed {G : Type u} [AlgebraOf σ G] [Nontrivial G] (hG : ModelsEquations E G) :
    IsMixedResidual (σ:=σ) R.A G := by
  obtain ⟨D,hD,p,e,he,_⟩ := R.subdirect hG
  exact ⟨D,hD,p,e,he⟩

theorem mixed_models {G : Type u} [AlgebraOf σ G] (h : IsMixedResidual (σ:=σ) R.A G) :
    ModelsEquations E G := by
  obtain ⟨D,_,p,e,he⟩ := h
  intro q hq a
  apply he
  funext d
  let f : Hom σ G (R.A (p d)) :=
    ⟨fun x => e.toFun x d,fun o b => congrFun (e.preserves o b) d⟩
  exact (Term.eval_hom f q.left a).trans
    ((R.models (p d) q hq (fun i => f.toFun (a i))).trans (Term.eval_hom f q.right a).symm)

theorem mixed_iff {G : Type u} [AlgebraOf σ G] [Nontrivial G] :
    IsMixedResidual (σ:=σ) R.A G ↔ ModelsEquations E G :=
  ⟨R.mixed_models,R.nontrivial_mixed⟩

theorem factor_mixed (i : Fin R.m) : IsMixedResidual (σ:=σ) R.A (R.A i) :=
  R.nontrivial_mixed (R.models i)

end Roster

/-- The unique singleton model for the original signature. -/
def One (_σ : Signature.{v}) := PUnit.{u+1}

instance : Unique (One.{u,v} σ) := inferInstanceAs (Unique PUnit.{u+1})
instance : AlgebraOf σ (One.{u,v} σ) := ⟨fun _ _ => default⟩

theorem one_models : ModelsEquations E (One.{u,v} σ) :=
  fun _ _ _ => Subsingleton.elim _ _

def toOne (σ : Signature.{v}) (G : Type u) [AlgebraOf σ G] : Hom σ G (One.{u,v} σ) :=
  ⟨fun _ => default,fun _ _ => Subsingleton.elim _ _⟩

/-- Hosts and guests of the entire equational variety are nonempty. -/
structure Model (E : Set (Equation σ)) where
  Carrier : Type u
  [alg : AlgebraOf σ Carrier]
  [pop : Nonempty Carrier]
  model : ModelsEquations E Carrier

attribute [instance] Model.alg Model.pop

def oneModel (E : Set (Equation σ)) : Model.{u,v} E :=
  ⟨One.{u,v} σ,one_models⟩

def Covers («λ» κ : Cardinal.{u}) {J : Type u} (H : J → Model.{u,v} E) : Prop :=
  (∀ j, #((H j).Carrier) ≤ κ) ∧
    ∀ (G : Type u) [AlgebraOf σ G] [Nonempty G], ModelsEquations E G → #G ≤ «λ» →
      ∃ (j : J) (e : Hom σ G (H j).Carrier), Function.Injective e.toFun

def WholeHostCosts (E : Set (Equation σ)) («λ» κ : Cardinal.{u}) : Set Cardinal.{u} :=
  {a | ∃ (J : Type u) (H : J → Model.{u,v} E), #J = a ∧ Covers «λ» κ H}

def TrivialVariety (E : Set (Equation σ)) : Prop :=
  ∀ (G : Type u) [AlgebraOf σ G], ModelsEquations E G → Subsingleton G

def AllAbelian (E : Set (Equation σ)) : Prop :=
  ∀ (G : Type u) [AlgebraOf σ G], ModelsEquations E G →
    ∀ x y : G, (Congruence.totalCommutator (σ:=σ) (A:=G)).Rel x y → x = y

/-- The fixed name has arity zero. Requiring preservation for every operation
also forces every other named constant to have the same interpretation. -/
def CommonZero (E : Set (Equation σ)) : Prop :=
  ∃ (z : σ.Op) (hz : σ.arity z = 0),
    ∀ (G : Type u) [AlgebraOf σ G], ModelsEquations E G →
      let x : G := AlgebraOf.eval (σ:=σ) z (fun i => Fin.elim0 (Fin.cast hz i))
      ∀ o : σ.Op, AlgebraOf.eval (σ:=σ) o (fun _ => x) = x

namespace Roster
variable (R : Roster.{u,v} E)

abbrev Mixed (G : Type u) [AlgebraOf σ G] := IsMixedResidual (σ:=σ) R.A G

theorem restrict {G H : Type u} [AlgebraOf σ G] [AlgebraOf σ H] (e : Hom σ G H)
    (he : Function.Injective e.toFun) (h : R.Mixed H) : R.Mixed G := by
  obtain ⟨D,hD,p,f,hf⟩ := h
  exact ⟨D,hD,p,BooleanPower.compose f e,hf.comp he⟩

def isolated : Prop := ¬ R.Mixed (One.{u,v} σ)

def correction : Cardinal.{u} := if R.isolated then 1 else 0

theorem empty_iff_trivial : R.m = 0 ↔ TrivialVariety.{u,v} E := by
  constructor
  · intro h G _ hG
    rcases subsingleton_or_nontrivial G with hS | hN
    · exact hS
    obtain ⟨D,hD,p,_,_⟩ := R.nontrivial_mixed hG
    have i := p (Classical.choice hD)
    exact False.elim (Nat.not_lt_zero i.val (i.isLt.trans_eq h))
  · intro h
    by_contra hm
    let i : Fin R.m := ⟨0,Nat.pos_of_ne_zero hm⟩
    obtain ⟨x,y,hxy⟩ := exists_pair_ne (R.A i)
    exact hxy ((h _ (R.models i)).elim x y)

variable {«λ» κ : Cardinal.{u}}

private theorem bound_one (h : Cardinal.aleph0 ≤ κ) :
    #(One.{u,v} σ) ≤ κ := Cardinal.mk_le_aleph0.trans h

/-- Mixed hosts may have empty carriers in signatures without constants.
Replace any such host by a singleton before taking a family of whole models. -/
private theorem replaceHost (hκ : Cardinal.aleph0 ≤ κ)
    (H : MixedResidualCarrier (σ:=σ) R.A) (h : #H.Carrier ≤ κ) :
    ∃ K : Model.{u,v} E, #K.Carrier ≤ κ ∧
      ∀ (G : Type u) [AlgebraOf σ G] [Nonempty G] (e : Hom σ G H.Carrier),
      Function.Injective e.toFun → ∃ f : Hom σ G K.Carrier, Function.Injective f.toFun := by
  by_cases hn : Nonempty H.Carrier
  · exact ⟨⟨H.Carrier,R.mixed_models H.mixed⟩,h,fun _ _ _ e he => ⟨e,he⟩⟩
  refine ⟨oneModel E,bound_one (σ:=σ) hκ,?_⟩
  intro G _ hG e _
  exact False.elim (hn ⟨e.toFun (Classical.choice hG)⟩)

private theorem upper (hκ : Cardinal.aleph0 ≤ κ) {b : Cardinal.{u}}
    (hb : b ∈ MixedResidualHostCosts (σ:=σ) R.A «λ» κ) :
    b + R.correction ∈ WholeHostCosts E «λ» κ := by
  obtain ⟨J,H,rfl,hsize,hcovers⟩ := hb
  choose K hK liftHost using fun j => R.replaceHost hκ (H j) (hsize j)
  have coversMixed (G : Type u) [AlgebraOf σ G] [Nonempty G] (h : R.Mixed G) (hg : #G ≤ «λ») :
      ∃ (j : J) (f : Hom σ G (K j).Carrier), Function.Injective f.toFun := by
    obtain ⟨j,e,he⟩ := hcovers G h hg
    exact ⟨j,liftHost j G e he⟩
  by_cases hi : R.isolated
  · rw [correction,ite_eq_left hi,←Cardinal.mk_option]
    let H' : Option J → Model.{u,v} E
      | none => oneModel E
      | some j => K j
    refine ⟨Option J,H',rfl,?_,?_⟩
    · rintro (_|j)
      · exact bound_one (σ:=σ) hκ
      · exact hK j
    intro G _ _ hG hg
    rcases subsingleton_or_nontrivial G with hS | hN
    · exact ⟨none,toOne σ G,Function.injective_of_subsingleton _⟩
    obtain ⟨j,f,hf⟩ := coversMixed G (R.nontrivial_mixed hG) hg
    exact ⟨some j,f,hf⟩
  · rw [correction,ite_eq_right hi,add_zero]
    refine ⟨J,K,rfl,hK,?_⟩
    intro G _ _ hG hg
    apply coversMixed G _ hg
    rcases subsingleton_or_nontrivial G with hS | hN
    · exact R.restrict (toOne σ G) (Function.injective_of_subsingleton _) (not_not.mp hi)
    · exact R.nontrivial_mixed hG

private theorem lower (hlam : Cardinal.aleph0 ≤ «λ») {b : Cardinal.{u}}
    (hb : IsLeast (MixedResidualHostCosts (σ:=σ) R.A «λ» κ) b) {a : Cardinal.{u}}
    (ha : a ∈ WholeHostCosts E «λ» κ) : b + R.correction ≤ a := by
  obtain ⟨J,H,rfl,hsize,hcovers⟩ := ha
  let I := {j : J // Nontrivial (H j).Carrier}
  let K (j : I) : MixedResidualCarrier (σ:=σ) R.A :=
    { Carrier := (H j.val).Carrier
      mixed := by
        have := j.property
        exact R.nontrivial_mixed (H j.val).model }
  have hbI : b ≤ #I := by
    apply hb.2
    refine ⟨I,K,rfl,fun j => hsize j.val,?_⟩
    intro G _ h hg
    rcases subsingleton_or_nontrivial G with hS | hN
    · obtain ⟨D,hD,p,f,_⟩ := h
      let d := Classical.choice hD
      let g : Hom σ G (R.A (p d)) :=
        ⟨fun x => f.toFun x d,fun o a => congrFun (f.preserves o a) d⟩
      obtain ⟨j,e,he⟩ := hcovers _ (R.models (p d)) (Cardinal.mk_le_aleph0.trans hlam)
      exact ⟨⟨j,he.nontrivial⟩,BooleanPower.compose e g,Function.injective_of_subsingleton _⟩
    obtain ⟨j,e,he⟩ := hcovers G (R.mixed_models h) hg
    exact ⟨⟨j,he.nontrivial⟩,e,he⟩
  by_cases hi : R.isolated
  · obtain ⟨j,e,he⟩ := hcovers (One.{u,v} σ) one_models (bound_one hlam)
    have hj (i : I) : j ≠ i.val := by
      intro h
      have : Nontrivial (H j).Carrier := h.symm ▸ i.property
      exact hi (R.restrict e he (R.nontrivial_mixed (H j).model))
    let g : Option I → J
      | none => j
      | some i => i.val
    have hg : Function.Injective g := by
      rintro (_|x) (_|y) h
      · rfl
      · exact False.elim (hj y h)
      · exact False.elim (hj x h.symm)
      · exact congrArg some (Subtype.ext h)
    rw [correction,ite_eq_left hi]
    exact (add_le_add_left hbI 1).trans (Cardinal.mk_option ▸ Cardinal.mk_le_of_injective hg)
  · rw [correction,ite_eq_right hi,add_zero]
    exact hbI.trans (Cardinal.mk_le_of_injective (Subtype.val_injective (p:=fun j => Nontrivial (H j).Carrier)))

end Roster

def commonZeroCost (E : Set (Equation σ)) («λ» κ : Cardinal.{u}) : Cardinal.{u} :=
  if AllAbelian.{u,v} E then 1 else sInf (BooleanHostCosts «λ» κ)

namespace Roster
variable (R : Roster.{u,v} E)

abbrev Maxima := MaximalProfileClasses (σ:=σ) R.A

def profileSum («λ» κ : Cardinal.{u}) : Cardinal.{u} :=
  Cardinal.sum (maximalProfilePrintedCost (σ:=σ) R.A «λ» κ)

def full (hm : R.m ≠ 0) : OrderedProfile (σ:=σ) R.A :=
  ⟨Finset.univ,⟨⟨0,Nat.pos_of_ne_zero hm⟩,Finset.mem_univ _⟩⟩

private theorem fill (hz : CommonZero.{u,v} E) :
    ∃ z : ∀ i, R.A i, ∀ i (o : σ.Op), AlgebraOf.eval (σ:=σ) o (fun _ => z i) = z i := by
  obtain ⟨z,hz',h⟩ := hz
  exact ⟨fun _ => AlgebraOf.eval (σ:=σ) z (fun i => Fin.elim0 (Fin.cast hz' i)),
    fun i => h (R.A i) (R.models i)⟩

theorem singleton_mixed (hz : CommonZero.{u,v} E) (hm : R.m ≠ 0) :
    R.Mixed (One.{u,v} σ) := by
  obtain ⟨z,hz'⟩ := R.fill hz
  let i : Fin R.m := ⟨0,Nat.pos_of_ne_zero hm⟩
  let f : Hom σ (One.{u,v} σ) (R.A i) := ⟨fun _ => z i, fun o _ => (hz' i o).symm⟩
  exact R.restrict f (Function.injective_of_subsingleton _) (R.factor_mixed i)

/-- The same named zero fills each unused coordinate, also for operations of arity zero. -/
theorem full_dominates (hz : CommonZero.{u,v} E) (hm : R.m ≠ 0)
    (S : OrderedProfile (σ:=σ) R.A) : ProfileDominates (σ:=σ) R.A S (R.full hm) := by
  obtain ⟨z,hz'⟩ := R.fill hz
  let f (x : ProfileProduct (σ:=σ) R.A S) : ProfileProduct (σ:=σ) R.A (R.full hm) :=
    fun i => if h : i.val ∈ S.val then x ⟨i.val,h⟩ else z i.val
  have hf (o : σ.Op) (a : Fin (σ.arity o) → ProfileProduct (σ:=σ) R.A S) :
      f (AlgebraOf.eval (σ:=σ) o a) = AlgebraOf.eval (σ:=σ) o (fun k => f (a k)) := by
    funext i
    change (if h : i.val ∈ S.val then AlgebraOf.eval (σ:=σ) o (fun k => a k ⟨i.val,h⟩) else z i.val) =
      AlgebraOf.eval (σ:=σ) o (fun k => if h : i.val ∈ S.val then a k ⟨i.val,h⟩ else z i.val)
    by_cases h : i.val ∈ S.val
    · simp only [dite_eq_left h]
    · simp only [dite_eq_right h]
      exact (hz' i.val o).symm
  have hinj : Function.Injective f := by
    intro x y h
    funext i
    have he := congrFun h ⟨i.val,Finset.mem_univ _⟩
    simpa only [f,dite_eq_left i.property] using he
  exact (profileDominates_iff_residual R.A S (R.full hm)).mpr
    (residual_restrict (⟨f,hf⟩ : Hom σ _ _) hinj residual_self)

def UniqueMaximum (hm : R.m ≠ 0) : Prop :=
  ∃ q : R.Maxima, q.val = profileClass (σ:=σ) R.A (R.full hm) ∧ ∀ p : R.Maxima, p = q

theorem unique_maximum (hz : CommonZero.{u,v} E) (hm : R.m ≠ 0) : R.UniqueMaximum hm := by
  let M := profileClass (σ:=σ) R.A (R.full hm)
  have hM (p : ProfileClasses (σ:=σ) R.A) : p ≤ M := by
    rw [←profileClass_rep R.A p]
    exact (profileClass_le_iff R.A _ _).mpr (R.full_dominates hz hm _)
  exact ⟨⟨M,fun _ _ => hM _⟩,rfl,fun p => Subtype.ext (le_antisymm (hM _) (p.property (hM _)))⟩

private theorem maximal_abelian (hz : CommonZero.{u,v} E) (hm : R.m ≠ 0)
    (q : R.Maxima) (hq : q.val = profileClass (σ:=σ) R.A (R.full hm)) :
    profileIsAbelian R.A (profileRepresentative (σ:=σ) R.A q.val) ↔ AllAbelian.{u,v} E := by
  constructor
  · intro hab G _ hG x y hxy
    rcases subsingleton_or_nontrivial G with hS | hN
    · exact hS.elim _ _
    obtain ⟨S,hS⟩ := (isMixedResidual_iff_some_profile R.A).mp (R.nontrivial_mixed hG)
    have hdom : profileClass (σ:=σ) R.A S ≤ q.val := by
      rw [hq]
      exact (profileClass_le_iff R.A _ _).mpr (R.full_dominates hz hm S)
    obtain ⟨I,_,e,he⟩ := residual_trans hS (profile_residual_in_maximal R.A S q hdom)
    have hAb : TermAbelian σ (MaximalProfileBase (σ:=σ) R.A q) :=
      ActualDifferenceTerm.actual_term_abelian_of_zero_total_commutator hab
    apply he
    funext i
    let f : Hom σ G (MaximalProfileBase (σ:=σ) R.A q) :=
      ⟨fun g => e.toFun g i,fun o a => congrFun (e.preserves o a) i⟩
    exact hxy f.ker (f.ker_termAbelianModulo hAb)
  · intro h
    exact h _ (profileProduct_models_original_equations R.A _ R.models)

theorem sum_zero_case (hz : CommonZero.{u,v} E) (hm : R.m ≠ 0) («λ» κ : Cardinal.{u}) :
    R.profileSum «λ» κ = commonZeroCost E «λ» κ := by
  obtain ⟨q,hq,huniq⟩ := R.unique_maximum hz hm
  have hp : maximalProfilePrintedCost (σ:=σ) R.A «λ» κ = fun _ => commonZeroCost E «λ» κ := by
    funext p
    rw [huniq p,maximalProfilePrintedCost,commonZeroCost]
    simp only [R.maximal_abelian hz hm q hq]
  have : Subsingleton R.Maxima := ⟨fun p r => (huniq p).trans (huniq r).symm⟩
  have : Nonempty R.Maxima := ⟨q⟩
  rw [profileSum,hp,Cardinal.sum_const,Cardinal.mk_eq_one]
  simp

theorem empty_sum (hm : R.m = 0) («λ» κ : Cardinal.{u}) : R.profileSum «λ» κ = 0 := by
  have empty (q : R.Maxima) : False := by
    obtain ⟨i,_⟩ := (profileRepresentative (σ:=σ) R.A q.val).property
    exact Nat.not_lt_zero i.val (i.isLt.trans_eq hm)
  have emp : IsEmpty R.Maxima := ⟨empty⟩
  have hp : maximalProfilePrintedCost (σ:=σ) R.A «λ» κ = fun _ => (0 : Cardinal.{u}) :=
    funext fun q => False.elim (empty q)
  rw [profileSum,hp,Cardinal.sum_const]
  simp

theorem empty_isolated (hm : R.m = 0) : R.isolated := by
  rintro ⟨D,hD,p,_,_⟩
  let i := p (Classical.choice hD)
  exact Nat.not_lt_zero i.val (i.isLt.trans_eq hm)

/-- A variety with no nontrivial SI has a one-host cost. Otherwise add one
exactly when no nonempty mixed power contains the singleton. -/
def printedCost («λ» κ : Cardinal.{u}) : Cardinal.{u} :=
  if R.m = 0 then 1 else R.profileSum «λ» κ + R.correction

theorem printed_cost_isLeast [Finite σ.Op] (hCM : EquationsCongruenceModular E (PUnit.{u+1}))
    («λ» κ : Cardinal.{u}) (hlam : Cardinal.aleph0 ≤ «λ») (hlamκ : «λ» ≤ κ) :
    IsLeast (WholeHostCosts E «λ» κ) (R.printedCost «λ» κ) := by
  have hm : IsLeast (MixedResidualHostCosts (σ:=σ) R.A «λ» κ) (R.profileSum «λ» κ) :=
    (printed_mixed_profile_host_numbers_15_12_3_exact R.A R.models hCM «λ» κ hlam hlamκ).1
  have h : IsLeast (WholeHostCosts E «λ» κ) (R.profileSum «λ» κ + R.correction) :=
    ⟨R.upper (hlam.trans hlamκ) hm.1,fun _ => R.lower hlam hm⟩
  by_cases h0 : R.m = 0
  · rw [printedCost,ite_eq_left h0]
    rw [R.empty_sum h0,correction,ite_eq_left (R.empty_isolated h0),zero_add] at h
    exact h
  · rw [printedCost,ite_eq_right h0]
    exact h

theorem printed_cost_zero (hz : CommonZero.{u,v} E) («λ» κ : Cardinal.{u}) :
    R.printedCost «λ» κ = commonZeroCost E «λ» κ := by
  by_cases h0 : R.m = 0
  · have hab : AllAbelian.{u,v} E :=
      fun G _ hG x y _ => ((R.empty_iff_trivial.mp h0) G hG).elim x y
    rw [printedCost,ite_eq_left h0,commonZeroCost,ite_eq_left hab]
  · have hn : ¬ R.isolated := fun hi => hi (R.singleton_mixed hz h0)
    rw [printedCost,ite_eq_right h0,correction,ite_eq_right hn,add_zero,R.sum_zero_case hz h0]

end Roster

end
end InvariantsUniversality.ResidualDetector.Whole
