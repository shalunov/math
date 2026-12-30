import B2ChoicePrefix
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

set_option maxHeartbeats 1200000

theorem sequence_of_choices (p : V.Map P V.omega X) (m : V.Map I X V.omega) :
    ∃ J, V.Map J V.omega V.omega ∧ ∀ i, V.mem i V.omega → V.app J i = V.app I (V.app P i) := by
  obtain ⟨R,r⟩ := V.relate V.omega V.omega (push P (V.env I))
    (fun s => ∃ x, V.atPair (s 2) (s 0) x ∧ V.atPair (s 3) x (s 1)) (by sets16410)
  change V.Rel V.omega V.omega R (fun i y => ∃ x, V.atPair P i x ∧ V.atPair I x y) at r
  obtain ⟨J,s,u⟩ := select r (fun i l => by
    have b := p.2 _ l
    have a := m.2 _ b.1
    exact ⟨_,a.1,_,b.2,a.2⟩)
  refine ⟨J,s,?_⟩
  intro i k
  obtain ⟨x,j,t⟩ := u _ k
  exact (map_at m t).symm.trans (congrArg (V.app I) (map_at p j).symm)

/-- A position table and the chosen indices. Domains are read from the
    moves themselves. They increase strictly along the actual play. -/
structure choiceRun (V : ZFCModel.{0}) (R F P I d : V.obj) : Prop where
  indices : V.Map I V.omega V.omega
  least : ∀ n, V.mem n V.omega → LeastLegal V R F (V.app P n) (V.app I n)
  larger : ∀ i j, V.mem j V.omega → V.mem i j →
    V.mem (V.app d (V.app F (V.app I i))) (V.app d (V.app F (V.app I j)))

theorem choiceRun.hits (t : choiceRun V R F P I d) (l : V.mem i V.omega)
    (v : V.mem e V.omega) (later : ∀ k, k = i ∨ V.mem k i → V.mem (V.app I k) e)
    (before : ∀ j, V.mem j e → V.mem (V.app d (V.app F j)) (V.app d (V.app F e)))
    (leg : ∀ k, V.mem k V.omega → (i = k ∨ V.mem i k) →
      V.mem (V.app d (V.app F (V.app I k))) (V.app d (V.app F e)) →
      V.atPair R (V.app P (V.succ k)) (V.app F e))
    (m : V.Map F V.omega D) :
    ∃ n, V.mem n V.omega ∧ V.mem i n ∧ V.app I n = e :=
  least_move_hits (V := V) (I := I) (P := P) (R := R) (F := F) t.indices (indices_injective (I := I) (fun j => V.app d (V.app F j)) t.larger)
    t.least l v later (fun k w b a => ⟨_,(m.2 _ v).2,leg k w b (before _ a)⟩)


end IU13B2.Dyadic.InternalTree.Loom
