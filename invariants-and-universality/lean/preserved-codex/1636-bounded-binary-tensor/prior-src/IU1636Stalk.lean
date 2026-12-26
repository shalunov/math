import IU1636Semigroup

/-! A local named countermodel gives an actual countermodel in each
ultrafilter through its condition. No countable meets are evaluated by
the ultrafilter. Each equation is read on a single Boolean condition. -/
noncomputable section
namespace IU.Model1636.Hosts.Semi
open Steps Cardinal IU1632 IU1645 IU.Root.Ch17.JointGroups.Boundary
variable {A : Type} [CompleteBooleanAlgebra A] {p : A} {E : Theory A}

def active (p : A) (E : Theory A) (U : Ultra A) : Set (Word × Word) :=
  {w | U.holds (p ⊓ E w)}

structure Fibre (p : A) (E : Theory A) (U : Ultra A) where
  X : Type
  inst : SemigroupWithZero X
  a : X
  b : X
  c : X
  nz : letI := inst; a * b * c ≠ 0
  models : letI := inst; IU.Root.Ch17.JointGroups.Boundary.Models (active p E U) X

attribute [instance] Fibre.inst

theorem quotient_model {G : Semi A} {o : Point A} (hg : G.Models p E o)
    (U : Ultra A) (hu : U.holds p) :
    ∃ (X : Type) (inst : SemigroupWithZero X), letI := inst
      ∃ π : {x // G.has p x} → X, Function.Surjective π ∧
      π ⟨o,hg.zero⟩ = 0 ∧
      (∀ x y : {x // G.has p x}, π ⟨G.mul x.val y.val,hg.mul_mem _ le_rfl _ _ x.property y.property⟩ = π x * π y) ∧
      (∀ x y, π x = π y ↔ U.holds (x.val.agree y.val)) ∧
      IU.Root.Ch17.JointGroups.Boundary.Models (active p E U) X := by
  classical
  let M := {x // G.has p x}
  let R : Setoid M := {
    r := fun x y => U.holds (x.val.agree y.val)
    iseqv := ⟨fun x => U.up (refl p x.val) hu,fun {x y} hxy =>
      U.up (Index.agree_symm x.val y.val).le hxy,fun {x y z} hxy hyz =>
        U.up (Index.agree_trans _ _ _) (U.meet hxy hyz)⟩ }
  let π : M → Quotient R := Quotient.mk R
  let m (x y : M) : M := ⟨G.mul x.val y.val,hg.mul_mem p le_rfl _ _ x.property y.property⟩
  let o' : M := ⟨o,hg.zero⟩
  have compat (x y z t : M) (hx : R.r x z) (hy : R.r y t) : π (m x y) = π (m z t) := by
    apply Quotient.sound
    exact U.up (hg.mul_congr _ inf_le_left x.val y.val z.val t.val
      (inf_le_left.trans x.property) (inf_le_left.trans y.property)
      (inf_le_right.trans inf_le_left) (inf_le_right.trans inf_le_right)) (U.meet hu (U.meet hx hy))
  let inst : SemigroupWithZero (Quotient R) := {
    zero := π o'
    mul := Quotient.lift₂ (fun x y => π (m x y)) compat
    zero_mul := by
      intro x
      induction x using Quotient.inductionOn with
      | _ x => exact Quotient.sound (s := R) (a := m o' x) (b := o') (U.up (hg.left _ le_rfl x.val x.property) hu)
    mul_zero := by
      intro x
      induction x using Quotient.inductionOn with
      | _ x => exact Quotient.sound (s := R) (a := m x o') (b := o') (U.up (hg.right _ le_rfl x.val x.property) hu)
    mul_assoc := by
      intro x y z
      induction x using Quotient.inductionOn with
      | _ x =>
        induction y using Quotient.inductionOn with
        | _ y =>
          induction z using Quotient.inductionOn with
          | _ z => exact Quotient.sound (s := R) (a := m (m x y) z) (b := m x (m y z)) (U.up (hg.assoc _ le_rfl x.val y.val z.val x.property y.property z.property) hu) }
  refine ⟨Quotient R,inst,π,Quotient.mk_surjective,rfl,fun _ _ => rfl,
    fun _ _ => ⟨Quotient.exact,Quotient.sound (s := R)⟩,?_⟩
  · intro w hw v
    choose u hu' using fun i => Quotient.exists_rep (v i)
    let ev : Word → M := fun t =>
      ⟨G.eval o (fun i => (u i).val) t, by
        induction t with
        | zero => exact hg.zero
        | var i => exact (u i).property
        | mul x y ih jh => exact hg.mul_mem _ le_rfl _ _ ih jh⟩
    have he (t : Word) : t.eval v = π (ev t) := by
      induction t with
      | zero => rfl
      | var i => exact (hu' i).symm
      | mul x y ih jh => rw [Word.eval,ih,jh]; rfl
    rw [he,he]
    apply Quotient.sound
    exact U.up (hg.eqns _ inf_le_left w inf_le_right (fun i => (u i).val)
      (fun i => inf_le_left.trans (u i).property)) hw

theorem stalk (h : Counter E p) (U : Ultra A) (hu : U.holds p) :
    Nonempty (Fibre p E U) := by
  classical
  obtain ⟨G,o,hg,a,b,c,ha,hb,hc,hn⟩ := h
  obtain ⟨X,inst,π,_,hz,hm,he,ht⟩ := quotient_model hg U hu
  let x := (⟨a,ha⟩ : {x // G.has p x})
  let y := (⟨b,hb⟩ : {x // G.has p x})
  let z := (⟨c,hc⟩ : {x // G.has p x})
  refine ⟨⟨X,inst,π x,π y,π z,?_,ht⟩⟩
  rw [← hm,← hm,← hz,ne_eq,he]
  exact (U.neg _).mp (U.up hn hu)

theorem fibres (h : Counter E p) (hp : ⊥ < p) : Nonempty (∀ U : Ultra A, Fibre p E U) := by
  classical
  obtain ⟨W,hw⟩ := Ultra.through hp
  obtain ⟨Y⟩ := stalk h W hw
  have ex (U : Ultra A) : Nonempty (Fibre p E U) := by
    by_cases hu : U.holds p
    · exact stalk h U hu
    · exact ⟨⟨Y.X,Y.inst,Y.a,Y.b,Y.c,Y.nz,fun _ hw => (hu (U.up inf_le_left hw)).elim⟩⟩
  exact ⟨fun U => Classical.choice (ex U)⟩

end IU.Model1636.Hosts.Semi
