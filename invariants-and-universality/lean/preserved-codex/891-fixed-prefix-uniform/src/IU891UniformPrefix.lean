import IU891UniformGlue

/-! Induction on the model's entire omega. The schedule is a fixed
    parameter. Both the terminal set and the relation are quantified
    inside the formula, so the step can substitute the code relation. -/
noncomputable section
namespace IU891.Timed.Uniform
universe u v
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 5500

section
open IU.SmallTests
variable {X : Type u} [L.Structure X] {α : Type v}

def principle (P i c w : X) : Prop :=
  ∀ A R, Large P i A c w →
    (∀ x, MapTo x i c → x ∈ₘ A → ∃ y, y ∈ₘ c ∧ Get R x y) →
    ∃ H L B, PowerOf H i c ∧ MapTo L H c ∧ Large P i B c w ∧
      ∀ x, MapTo x i c → x ∈ₘ B → x ∈ₘ A ∧ ∀ y, Get L x y → Get R x y

theorem principleD (P i c w : α) :
    D (fun e : α → X => principle (e P) (e i) (e c) (e w)) := by
  unfold principle
  apply D.all; apply D.all; apply D.imp; apply D.Large; apply D.imp
  · apply D.all; apply D.imp; apply D.MapTo; apply D.imp; apply D.atom
    apply D.ex; apply D.conj; apply D.atom; apply D.Get
  apply D.ex; apply D.ex; apply D.ex
  apply D.conj; apply D.PowerOf; apply D.conj; apply D.MapTo
  apply D.conj; apply D.Large
  apply D.all; apply D.imp; apply D.MapTo; apply D.imp; apply D.atom
  apply D.conj; apply D.atom
  apply D.all; apply D.imp; apply D.Get; apply D.Get
end

open IU823FO (Model N S read)
open IU.SmallTests (MapTo Get Large param arg Env)
open IU862.Native.Bridge (bits)
open IU891.Ordered (Word)
attribute [local instance] IU891.Timed.structureOf
variable {M : Model.{u}} {μ : M.obj}

theorem principle_iff (P : M.obj) (i : N M) :
    principle P i.v (bits M) M.omega ↔ uniformAt P i := by
  constructor
  · intro h A R large total
    obtain ⟨H,L,B,p,m,l,r⟩ := h A R large total
    have eq : H = histories i :=
      M.ext _ _ fun x => (p x).trans (member (x:=x) (i:=i)).symm
    subst H
    refine ⟨L,B,m,l,fun x hx b => ?_⟩
    have a := r x hx b
    exact ⟨a.1,a.2 _ (read_at m.1 (member.mpr hx))⟩
  · intro h A R large total
    obtain ⟨L,B,m,l,r⟩ := h A R large total
    refine ⟨histories i,L,B,arrow_power _ _,m,l,fun x hx b => ?_⟩
    obtain ⟨a,g⟩ := r x hx b
    exact ⟨a,fun y t => by rwa [get_read m.1 t] at g⟩

theorem induction (ad : IU823FO.AD M) (hm : IU822Internal.fairCoin μ)
    (W : Word M) (n : N M) : uniformAt (schedule W n μ) n := by
  let P := schedule W n μ
  let f := fun e : Env M.obj =>
    principle (e (IU.SmallTests.param P)) (e arg) (e (IU.SmallTests.param (bits M))) (e (IU.SmallTests.param M.omega))
  have d : IU.SmallTests.D f := principleD _ _ _ _
  apply (principle_iff P n).mp
  refine (omega M).induct (zf M) f d ?_ ?_ n.v n.ok
  · intro e he
    obtain rfl := empty_eq M he
    exact (principle_iff P 0).mpr (zero P)
  · intro i j hi hj ih
    let k : N M := ⟨i,hi⟩
    have eq : j = (S k).v := succ_eq M hj
    subst j
    exact (principle_iff P (S k)).mpr (successor ad hm ((principle_iff P k).mp ih))

end IU891.Timed.Uniform

namespace IU891.Timed
open IU823FO (Model N read)
open IU.SmallTests (MapTo Get Large)
open IU862.Native.Bridge (bits)
open IU891.Ordered (Word)
attribute [local instance] structureOf
set_option autoImplicit false
universe u
variable {M : Model.{u}} {μ A R : M.obj}

/-- One internal selector on the full graph-history domain. Its agreement
    with the relation holds on one large subset of the original event. -/
theorem fixed_prefix_uniform (ad : IU823FO.AD M) (hm : IU822Internal.fairCoin μ)
    (W : Word M) (n : N M)
    (large : Large (schedule W n μ) n.v A (bits M) M.omega)
    (total : ∀ x, MapTo x n.v (bits M) → M.mem x A → ∃ y, M.mem y (bits M) ∧ Get R x y) :
    ∃ L B, MapTo L (histories n) (bits M) ∧
      Large (schedule W n μ) n.v B (bits M) M.omega ∧
      ∀ x, MapTo x n.v (bits M) → M.mem x B → M.mem x A ∧ Get R x (read M L x) :=
  Uniform.induction ad hm W n A R large total

end IU891.Timed
