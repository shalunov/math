import B2ReadBitLabels
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}
open IU16410.ZFCModel.Bank13B2 StemCode Rise
variable {π A U D H L R Q K Z P F N W : V.obj}

variable {F₀ : V.obj → V.obj}

theorem bitScan.graph (h : bitScan V F₀) :
    ∃ f, BorelMap V f ∧ ∀ x, V.mem x (C V) → V.app f x = F₀ x := by
  obtain ⟨m,b,k,φ,p,d⟩ := h
  obtain ⟨ρ,u⟩ := bitScan.routing k p
  let θ := IU11121.Extension.rename ρ φ
  obtain ⟨R,q⟩ := V.relate (C V) (C V) (fun n => k n V.empty)
    (fun s => ∀ i, V.mem i (s 1) ↔ θ.holds V.mem
       (push i (push (s 0) (push (s 1) (push (s 0) (push (s 0) (push (s 0)
         (fun n => s (n+2))))))))) (by
      apply ZFCModel.D.every
      apply ZFCModel.D.iff
      · exact ZFCModel.D.atom V 0 2
      refine ⟨IU11121.Extension.rename (push 0 (push 1 (push 2 (push 1 (push 1
        (push 1 (fun n => n+6))))))) θ,fun s => ?_⟩
      rw [IU11121.Extension.renamed]
      apply iff_of_eq
      apply congrArg (fun a => θ.holds V.mem a)
      funext i
      match i with
      | 0 | 1 | 2 | 3 | 4 | 5 | _+6 => rfl)
  have a (i r : V.obj) :
      θ.holds V.mem (push i (push r (push (F₀ r) (push r (push r (push r
        (fun n => k n V.empty))))))) ↔ V.mem i (F₀ r) := by
    unfold θ
    rw [IU11121.Extension.renamed,u]
    exact d i r
  obtain ⟨f,fm,l⟩ := select q (fun x _ => ⟨F₀ x,m x,fun i => (a i x).symm⟩)
  have v : ∀ x, V.mem x (C V) → V.app f x = F₀ x := by
    intro x t
    apply V.laws.ext
    intro i
    refine (l _ t i).trans ?_
    change θ.holds V.mem (push i (push x (push (V.app f x) (push x (push x (push x
        (fun n => k n V.empty))))))) ↔ V.mem i (F₀ x)
    unfold θ
    rw [IU11121.Extension.renamed,u]
    exact d i x
  exact ⟨f,borel_map ⟨fm,fun i _ => (b i).agree fun x j => by rw [v _ j]⟩,v⟩

end IU13B2.Dyadic.InternalTree.Loom
