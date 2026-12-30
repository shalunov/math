import B2CutBound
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

variable {i j n d e y₀ y₁ D₀ D₁ J δ : V.obj} {r : Bool}
variable {I E G σ μ ℬ ℛ χ Z₀ Δ : V.obj}
open IU13B1.Large
variable {κ ξ₀ ν₀ Y₀ Z₁ D₂ R₀ J₀ P₀ e₀ : V.obj}

theorem next_index (w : V.mem i V.omegaOne) (v : V.mem j V.omegaOne) (ij : V.mem i j) :
    V.succ i = j ∨ V.mem (V.succ i) j := by
  have o := V.laws.omegaOne_spec.1.1
  have l := ord_mem o v
  rcases V.ord_compare (ordinal_succ_native (ord_mem o w)) l with a|a
  · left
    apply V.laws.ext
    intro x
    refine ⟨?_,a _⟩
    intro h
    rcases (V.mem_succ _ _).mp h with r|rfl
    · exact l.1 _ ij _ r
    exact ij
  exact .inr a

theorem next_index_inside (w : V.mem i V.omegaOne) : V.mem (V.succ i) V.omegaOne := by
  have o := V.laws.omegaOne_spec
  obtain ⟨j,u,h⟩ := IU16410.ZFCModel.larger (M := V) (b := V.omegaOne) ⟨o.1,.inr o.2.1⟩ w
  exact (next_index w u h).elim (fun e => e.symm ▸ u) (o.1.1.1 _ u _)

theorem orderedBlock.positive (l : orderedBlock V V.omegaOne J f) :
    ∃ K g, V.sub K J ∧ (∀ i, V.mem i K → i ≠ V.empty) ∧ orderedBlock V V.omegaOne K g := by
  obtain ⟨R,r⟩ := V.relate V.omegaOne J (V.env f) (fun s =>
    ∃ j, j = V.succ (s 0) ∧ V.atPair (s 2) j (s 1)) (by sets16410)
  change V.Rel V.omegaOne J R (fun x y => ∃ j, j = V.succ x ∧ V.atPair f j y) at r
  obtain ⟨g,m,t⟩ := select r (fun i w =>
    ⟨_,(l.1.2 _ (next_index_inside w)).1,_,rfl,(l.1.2 _ (next_index_inside w)).2⟩)
  have eq (i) (w : V.mem i V.omegaOne) : V.app g i = V.app f (V.succ i) := by
    obtain ⟨_,rfl,a⟩ := t i w
    exact (map_at l.1 a).symm
  obtain ⟨K,j⟩ := V.cut J (push V.omegaOne (V.env g))
    (fun s => ∃ i, V.mem i (s 1) ∧ V.atPair (s 2) i (s 0)) (by sets16410)
  change ∀ x, V.mem x K ↔ V.mem x J ∧ ∃ i, V.mem i V.omegaOne ∧ V.atPair g i x at j
  refine ⟨K,g,fun _ w => ((j _).mp w).1,?_,⟨m.1,?_⟩,?_,?_⟩
  · intro x w
    obtain ⟨_,i,v,b⟩ := (j _).mp w
    rw [← map_at m b,eq _ v]
    exact nonempty_set (l.2.2 _ _ v (next_index_inside v) ((V.mem_succ _ _).mpr (.inr rfl)))
  · intro i w
    have a := m.2 _ w
    exact ⟨(j _).mpr ⟨a.1,i,w,a.2⟩,a.2⟩
  · intro x w
    obtain ⟨_,i,v,b⟩ := (j _).mp w
    exact ⟨i,v,map_at m b⟩
  intro i j u v h
  rw [eq _ u,eq _ v]
  exact l.2.2 _ _ (next_index_inside u) (next_index_inside v)
    ((V.mem_succ _ _).mpr (next_index u v h).symm)


end IU13B2.Dyadic.InternalTree.Loom
