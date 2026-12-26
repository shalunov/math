import IU642CompactProduction
import IU642Graphs

/-!
Theorem 6.4.2. All reals, classes, subsets, maps, tuples and lengths
belong to the same arbitrary ZF membership model. Determinacy is the
internal assertion on games on naturals. No well-foundedness or external
closure assumption on the model is used.
-/

open IU16410
noncomputable section
namespace IU823FO.CM642
universe u v
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
variable {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M}


theorem hit_three (ad : AD M) {B : M.obj} (h : Full M B) (r : Real M) :
    ∃ U, Triples M B U ∧ Reads U r := by
  obtain ⟨m,t,p,k,f,g⟩ := full_blocks ad h
  let x := tableMap t (player r 0)
  let y := tableMap t (player r 1)
  let z := tableMap t (player r 2)
  let U := threeSet M (cls x) (cls y) (cls z)
  have e : Signal r (num y z) (num x z) (num x y) := realize p k g (allMoves r)
  obtain ⟨a,b,c⟩ := e.apart
  have u : Three M U (cls x) (cls y) (cls z) :=
    ⟨mt (cls_eq x y).mp (massLarge.mp c),mt (cls_eq x z).mp (massLarge.mp b),
      mt (cls_eq y z).mp (massLarge.mp a),mem_threeSet _ _ _ _⟩
  refine ⟨U,⟨?_,_,_,_,u⟩,x,y,z,u,e⟩
  intro d hd
  rcases (u.2.2.2 d).mp hd with rfl|rfl|rfl <;> exact f _

theorem fixed_readout (ad : AD M) {Q : M.obj} (q : X2 M Q) :
    (∃ F, Witness M (Triples M) Q F ∧ ∀ U, Triples M Q U → M.atPair F U (readout M U)) ∧
    (∃ F, Witness M (Ordered3 M) Q F) ∧ (∃ F, Witness M (FiniteTuples M) Q F) := by
  apply graphs q
  intro B h d hd
  obtain ⟨r,rfl⟩ := (q d).mp hd
  obtain ⟨U,u,v⟩ := hit_three ad h r
  exact ⟨U,u,readout_eq v⟩

/-- Ternary part of Chan–Meehan Question 20.2, on the actual harmonic
quotient of the model. The Jónsson properties use ordered injective tuples. -/
theorem printed_CM202_ternary_6_4_2 (M : Model.{u}) (ad : AD M) :
    ∃ Q, X2 M Q ∧ UnorderedWitness M Q ∧ ¬ ThreeJonsson M Q ∧ ¬ FullJonsson M Q := by
  obtain ⟨Q,q⟩ := quotient_exists M
  obtain ⟨⟨F,w,_⟩,⟨_,a⟩,⟨_,b⟩⟩ := fixed_readout ad q
  exact ⟨Q,q,⟨F,w⟩,a.neg,b.neg⟩
end IU823FO.CM642
