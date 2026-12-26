import IUFixedValuation
import IUFixedBase

/-!
# Bounded Separation on ground sets

Use all the conditions of the indiscrete preorder on ω. Check names
give the columns, and the event for a bounded formula is absolute.
A single slice of the resulting ground table gives Separation.
-/

set_option autoImplicit false
noncomputable section
namespace IU1082.Conventional
open IUActualGroundForcing IUActualGroundForcing.Membership ZFSet Tables

def sliceSentence : Formula :=
  (A fun D => A fun F => A fun C => separate D fun i =>
    Eb C fun p => member (pack i p) F) 0

def sliceSentences : List Formula := [sliceSentence]

theorem sliceClosed (s : Formula) (hs : s ∈ sliceSentences) : s.Scoped 0 := by
  obtain rfl := List.mem_singleton.mp hs
  decide

theorem absolute (φ : Formula) (hb : isBounded φ) (M W : Z) (v : List Z) :
    φ.eval M v ↔ φ.eval W v := by
  induction φ generalizing v with
  | eq | mem => exact Iff.rfl
  | all | ex => contradiction
  | conj a b ia ib | disj a b ia ib | imp a b ia ib | iff a b ia ib =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp hb
    simp only [Formula.eval, ia ha v, ib hb v]
  | neg a ia => exact not_congr (ia hb v)
  | ball t a ia => exact forall_congr' fun _ => forall_congr' fun _ => ia hb _
  | bex t a ia => exact exists_congr fun _ => and_congr_right fun _ => ia hb _

variable {M : Z}

def indiscrete (B : GroundBase M) (tr : M.IsTransitive) (hw : ZFSet.omega ∈ M) :
    InternalForcing M where
  down := fun hy hx => tr.mem_trans hx hy
  carrier := ZFSet.omega
  orderCode := prod ZFSet.omega ZFSet.omega
  carrier_mem := hw
  order_mem := B.prod hw hw
  order_sub := fun {_} h => h
  refl := fun p => pair_mem_prod.mpr ⟨p.property,p.property⟩
  trans := fun {p _ r} _ _ => pair_mem_prod.mpr ⟨p.property,r.property⟩

theorem indiscrete_generic (B : GroundBase M) (tr : M.IsTransitive) (hw : ZFSet.omega ∈ M) :
    Generic (indiscrete B tr hw) Set.univ := by
  let p : (indiscrete B tr hw).Conditions := ⟨∅,omega_zero⟩
  refine ⟨⟨p,trivial⟩,?_,fun _ _ _ _ => trivial,?_⟩
  · intro q r _ _
    exact ⟨p,trivial,pair_mem_prod.mpr ⟨p.property,q.property⟩,
      pair_mem_prod.mpr ⟨p.property,r.property⟩⟩
  · intro D _ _ dense
    obtain ⟨q,_,hq⟩ := dense p
    exact ⟨q,trivial,hq⟩

theorem bounded_ground (tr : M.IsTransitive) (hM : ModelsGround M)
    (h : ∀ s ∈ tableSentences, s.Realize M [])
    (hs : ∀ s ∈ sliceSentences, s.Realize M []) (hw : ZFSet.omega ∈ M) :
    BoundedOps M := by
  have B := (hM.checkFragment (Initial.emptyOrder tr (tr.mem_trans omega_zero hw))).toGroundBase
  let P := indiscrete B tr hw
  have hG : Generic P Set.univ := indiscrete_generic B tr hw
  have C := hM.checkFragment P
  have sep : ∀ D ∈ M, ∀ F ∈ M, ∀ S ∈ M, DecisionFormula.Separate M D
      (fun i => ∃ p ∈ S, pair i p ∈ F) :=
    (realize_iff P (hM.base P) _ (sliceClosed _ (.head _))).mp (hs _ (.head _))
  refine ⟨B,tr,hw,fun _ hx => (hM.base P).internal_power P hx,?_⟩
  intro φ hb v hv X hX
  have fs : Fields P Set.univ X (fun i => i :: v) := by
    intro k
    cases k with
    | zero =>
      obtain ⟨F,hF,cov⟩ := checkGraph P C hX
      have corr := CheckFormula.correct P B cov.1
      have all := (CheckFormula.entry P corr (CheckFormula.canonical P B cov)).2.2
      exact ⟨checkName P,⟨F,hF,fun i hi _ => ⟨CheckFormula.value_eq P B cov.1,
        fun e => e.symm ▸ all _ hi⟩⟩,fun i _ => val_checkName P Set.univ hG.nonempty i⟩
    | succ k =>
      have hm : v.getD k ∅ ∈ M := by
        rw [List.getD_eq_getElem?_getD]
        cases he : v[k]? with
        | none => exact tr.mem_trans omega_zero hw
        | some y => exact hv y (List.mem_of_getElem? he)
      exact ⟨_,constant P hM hX (checkName_mem P C hm),
        fun _ _ => val_checkName P Set.univ hG.nonempty _⟩
  obtain ⟨F,hF,e⟩ := boundedEvents P hM h hX hG φ hb fs
  obtain ⟨D,hD,s⟩ := sep X hX F hF _ P.carrier_mem
  suffices D = ZFSet.sep (fun x => φ.eval M (x :: v)) X by rwa [← this]
  apply ZFSet.ext
  intro x
  rw [mem_sep,absolute φ hb M (extension P Set.univ)]
  constructor
  · intro hx
    obtain ⟨hxx,p,hp,hf⟩ := (s x (P.down hD hx)).mp hx
    exact ⟨hxx,(e x hxx).2.mpr ⟨⟨p,hp⟩,trivial,hf⟩⟩
  · rintro ⟨hx,he⟩
    obtain ⟨p,_,hf⟩ := (e x hx).2.mp he
    exact (s x (P.down hX hx)).mpr ⟨hx,_,p.property,hf⟩

end IU1082.Conventional
