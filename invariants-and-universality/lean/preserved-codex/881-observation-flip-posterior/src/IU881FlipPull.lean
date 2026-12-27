import IU881EventIntegral
import IU862FairOrbit
import IU222Flip
import IU222CertifiedBorelIndex
open IU16410 IU823FO Classical
noncomputable section
namespace IU881.Freeze
open IU821FO IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw IU862.Native.Bridge
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 6200000
set_option maxRecDepth 6400
variable {G B μ ν E X Y Z F L R T U H : M.obj} {p x : Real M} {a n w k : N M} {Dset : M.obj}
         {Γ : Type u} {A : Ctx M Γ} {i j : Γ → N M} {y : Γ → Real M} {f g : Γ → M.obj}
variable (d : HistoryData M) {b : N M}
variable {W P Q : Real M → M.obj}
open IU222FO.CertifiedRecoding

def flipPull (n : N M) (E : M.obj) :=
  tapeSet M (fun x => M.mem (orbitFlip n x).v E)

theorem flip_mem (n : N M) (E : M.obj) (z : Real M) :
    M.mem z.v (flipPull n E) ↔ M.mem (orbitFlip n z).v E :=
  tapeSet_real (P:=fun x => M.mem (orbitFlip n x).v E)
    (fun v => (orbitFlip_rv n v).v.mem (V.const _)) _

theorem flip_borel (n : N M) (u : M.mem E (ActualBorel M)) :
    M.mem (flipPull n E) (ActualBorel M) := by
  obtain ⟨g,v,c,r⟩ := continuous_tape_graph (F:=orbitFlip n)
    (orbitFlip_rv n (RV.view (V.root M))) (fun k => ⟨k,fun _ _ => orbitFlip_prefix n⟩)
  have eq : flipPull n E = IU882.inv M (IU882.C M) g E := by
    apply M.ext
    intro t
    rw [flipPull,tapeSet_mem (P:=fun x => M.mem (orbitFlip n x).v E)
      (fun v => (orbitFlip_rv n v).v.mem (V.const _)),IU882.inv_spec]
    apply and_congr_right
    intro h
    obtain ⟨z,rfl⟩ := (IU882.C_spec _).mp h
    rw [r,view_eq]
  rw [eq]
  exact preim_borel v c u

theorem flip_mass (m : NativeFair M μ) (n : N M) (u : M.mem E (ActualBorel M)) :
    read M μ (flipPull n E) = read M μ E :=
  orbitFlip_mass m n (flip_borel n u) u (flip_mem n E)

def liftedFlipPull (n : N M) (X : M.obj) :=
  liftSet M (flipPull n (IU862.Native.Bridge.pull M X))

theorem lifted_flip_mem (n : N M) (X z : M.obj) :
    M.mem z (liftedFlipPull n X) ↔ IU822Internal.binary z ∧
      M.mem (IU862.Native.Bridge.encode (orbitFlip n (IU862.Native.Bridge.decode M z))) X := by
  rw [liftedFlipPull,liftSet_spec,flip_mem,pull_real]

theorem lifted_flip_borel (n : N M) (h : IU822Internal.DiagProb.borel X) :
    IU822Internal.DiagProb.borel (liftedFlipPull n X) ∧
    IU862.Native.Bridge.pull M (liftedFlipPull n X) = flipPull n (IU862.Native.Bridge.pull M X) := by
  have b := flip_borel n (IU862.Native.Bridge.pull_borel X h)
  exact ⟨lift_borel b,pull_liftSet ((actualBorel_spec _).mp b).1⟩

theorem lifted_flip_mass (m : NativeFair M μ) (n : N M) (h : IU822Internal.DiagProb.borel X) (Z : M.obj) :
    IU822Internal.app (lawLift M (translatedFamily M) μ) (liftedFlipPull n X) Z ↔
      IU822Internal.app (lawLift M (translatedFamily M) μ) X Z := by
  obtain ⟨v,t⟩ := lifted_flip_borel n h
  have a := (translated_borel M).2
  have x : M.mem X (translatedFamily M) := (a _).mpr h
  have y : M.mem (liftedFlipPull n X) (translatedFamily M) := (a _).mpr v
  rw [lawLift_app μ y,lawLift_app μ x,t,
    flip_mass m n (IU862.Native.Bridge.pull_borel X h)]

theorem flip_join_degree (p : Real M) (n : N M) (z : Real M) :
    degree (join p z) = degree (join p (orbitFlip n z)) := by
  have h : IU222FO.TailEq z (orbitFlip n z) := orbitFlip_tail n z
  rw [← IU862.Native.join_degree_spec,← IU862.Native.join_degree_spec,IU222FO.tail_degree h]

def liveTape := tapeSet M (fun z => ∃ i, live M d.G d.B i z)
def flipCore (n : N M) := TapeMeet M (liveTape d) (flipPull n (liveTape d))
def otherName (n : N M) (z : Real M) := observes d (orbitFlip n z)

theorem flip_core_mem (n : N M) (z : Real M) :
    M.mem z.v (flipCore d n) ↔
      (∃ i, live M d.G d.B i z) ∧ (∃ j, live M d.G d.B j (orbitFlip n z)) := by
  have h : Region M (fun x => ∃ i, live M d.G d.B i x) := tape_ex (F:=live M d.G d.B) (fun v w => liveD' _ _ v w)
  rw [flipCore,tapeMeet_spec,flip_mem,liveTape,tapeSet_real h,tapeSet_real h]

theorem flip_core_borel (n : N M) : M.mem (flipCore d n) (ActualBorel M) :=
  borel_meet (live_borel _ _ _) (flip_borel n (live_borel _ _ _))

theorem flip_core_reductions (n : N M) (z : Real M) (h : M.mem z.v (flipCore d n)) :
    TLe (observes d z) (otherName d n z) ∧ TLe (otherName d n z) (observes d z) := by
  obtain ⟨⟨i,a⟩,⟨j,b⟩⟩ := (flip_core_mem d n z).mp h
  apply (degree_eq _ _).mp
  unfold otherName observes
  rw [observation_degree d.e a,observation_degree d.e b]
  exact d.e.2.2.1 i j _ _ a b (flip_join_degree _ n z)

end IU881.Freeze
