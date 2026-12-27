import ChartFold874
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


include z
theorem ord_onto (i : N RZ) : ∃ j : N B, i = ordN z j := ⟨⟨i.v,i.ok⟩,N.ext rfl⟩

theorem dyad_test (hc : maps B.toSets B.omega B.two C) (f : NativeFair B μ)
    (n m : N B) (P : N RZ → Prop) (h : IU821FO.Card P (ordN z m))
    (p : ∀ v, P v → IU821FO.Level (ordN z n) v)
    (e : IU892Transfer.Region C (fun x => P (Cyl (bits (sm_zf z) (sm_omega z) x) (ordN z n))) x)
    (i j : N B) :
    IU.SmallTests.PositiveAt (coinGraph B μ) x (ordN z i).v (pow (ordN z j)).v ↔
      stretch (ordN z i) (ordN z n) < stretch (ordN z m) (ordN z j) := by
  have a := region_mem z hc P _ e
  rw [← ord_pow,← ord_stretch,← ord_stretch]
  change IU.SmallTests.PositiveAt (coinGraph B μ) x i.v (pow j).v ↔ stretch i n < stretch m j
  rw [sm_lift a,fold_weight z hc f h p e,stretch_eq,stretch_eq]
  exact wt_mark n m i _ (IU821FO.pow_pos _)

theorem donor_fair (hc : maps B.toSets B.omega B.two C) (f : NativeFair B μ) :
    IU892Transfer.Fair (sm_zf z) (sm_omega z) (coinGraph B μ) C := by
  refine ⟨measure_graph z hc f,?_⟩
  intro n m P h p x e i j
  obtain ⟨n,rfl⟩ := ord_onto z n
  obtain ⟨m,rfl⟩ := ord_onto z m
  obtain ⟨i,rfl⟩ := ord_onto z i
  obtain ⟨j,rfl⟩ := ord_onto z j
  exact dyad_test z hc f n m P h p e i j

theorem donor_identity (ad : IU874.AD B.toSets) (hc : maps B.toSets B.omega B.two C) :
    ∃! μ, NativeFair B μ ∧ IU892Transfer.Fair (sm_zf z) (sm_omega z) (coinGraph B μ) C ∧
      (∀ D, B.sub D C → IU.SmallTests.Completed (coinGraph B μ) D C B.omega) := by
  obtain ⟨μ,f,m⟩ := fair_for_model z ad
  exact ⟨μ,⟨f,donor_fair z hc f,(donor_regular z ad hc f).2.2.2⟩,fun _ q => m _ q.1⟩

#print axioms dyad_test
#print axioms donor_fair
#print axioms donor_identity
end IU874.Link
