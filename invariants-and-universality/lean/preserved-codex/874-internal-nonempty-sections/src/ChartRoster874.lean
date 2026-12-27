import ChartSingle874
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1100000
set_option maxRecDepth 4000
open IU16410 IU823FO Classical
noncomputable section
universe u
namespace IU874.Link
variable {B : Model.{u}} {Γ : Type u} {A : Ctx B Γ}
variable {p q : Fn B} {n : N B}
open IU862.Native.Arithmetic IU862.Native.Iteration IU882
variable {k i j m : N B}

variable {I X Y U T R C Z F W H L e x y g : B.obj}
variable (z : ZF B.toSets)

variable {E D P K O a μ : B.obj}
open IU862.Native.Bridge IU822Internal.DiagProb
open IU.SmallTests.DMeasure
variable {s v r : B.obj}


open IU892Transfer (native)
local notation "RZ" => native (sm_zf z) (sm_omega z)
open IU862.Native.Iteration.Raw
open IU821FO (Cyl stretch pow)
open IU892Transfer (bits)
variable {b t : B.obj}


open IU821FO (Lists)
def firstSet {M : Model.{u}} (f : Fn M) (n w : N M) := ∃ i, i < n ∧ f i = w

def runRegion {C : B.obj} (j : N RZ) (f : Fn RZ) (n : N RZ) (A : B.obj) :=
  IU892Transfer.Region C
    (fun x => firstSet f n (Cyl (bits (sm_zf z) (sm_omega z) x) j)) A

theorem run_roster (C : B.obj) (j : N RZ) {f : Fn RZ} (p : Inside f) :
    ∃ g, ∀ i : N B, runRegion (C:=C) z j f (ordN z i) (read B g i.v) := by
  let P := fun n x => firstSet f n (Cyl (bits (sm_zf z) (sm_omega z) x) j)
  have a : IU892Transfer.Family RZ P := by
    intro Γ A a x d v
    apply D.exN (r:=fun t i => i < a t ∧ f i = Cyl (bits (sm_zf z) (sm_omega z) (x t)) j)
    have i := Num.norm (V.last A)
    exact (i.lt d.up).and (((FnV.fixed p).call i).eq
      (IU821FO.cylD (FnV.rd v.up).tape (Num.const _)))
  obtain ⟨g,b,t⟩ := IU892Transfer.row_graph (sm_zf z) (sm_omega z) a C
  refine ⟨g,fun i => ?_⟩
  obtain ⟨v,h⟩ := b.2.1 _ i.ok
  have w : read B g i.v = v :=
    pick_spec (p:=B.atPair g i.v) (sm_get.mp h) (fun y m => b.2.2 _ _ _ (sm_get.mpr m) h)
  rw [w]
  exact t (ordN z i) _ h

theorem initial_step {M : Model.{u}} {f : Fn M} {P : N M → Prop} {m i : N M}
    (h : Lists P m f) (l : i < m) (v : N M) :
    (firstSet f (S i) v ↔ firstSet f i v ∨ v = f i) ∧
      ¬ (firstSet f i v ∧ v = f i) := by
  constructor
  · constructor
    · rintro ⟨a,t,rfl⟩
      rcases ltS.mp t with rfl|u
      · exact .inr rfl
      · exact .inl ⟨_,u,rfl⟩
    · rintro (⟨a,t,rfl⟩|rfl)
      · exact ⟨_,ltS.mpr (le_of_lt t),rfl⟩
      · exact ⟨_,next _,rfl⟩
  · rintro ⟨⟨a,t,rfl⟩,u⟩
    exact ne_of_lt t (h.1 a i (IU823FO.trans t l) l u)

#print axioms run_roster
#print axioms initial_step
end IU874.Link
