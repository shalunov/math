import IU8101PScale
import IU862NativeFiniteHeadGridDock
open IU16410 IU823FO IU8111 Classical
open IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw
open IU862.Native.Bridge
noncomputable section
namespace IU8101.FO.Probability
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 4200000
set_option maxRecDepth 6100

def lead (M : Model.{u}) (z : M.obj) := (IU881.row M (view M z) 0).v
def dropRow (M : Model.{u}) (z : M.obj) := (TailTape M (view M z)).v

theorem lead_stream (M : Model.{u}) : Stream (reals M) (lead M) := by
  refine ⟨fun v => (IU881.rowV (RV.view v) (Num.const 0)).v,fun r => (IU881.row M _ 0).sub,
    fun i => ?_⟩
  apply (real_bit (cp (0 : N M) i)).on_chart
    ((V.const i.v).mem (IU881.rowV (RV.view (V.root M)) (Num.const 0)).v)
  intro x
  change Real M at x
  change M.mem _ x.v ↔ M.mem _ (IU881.row M (view M x.v) 0).v
  rw [view_eq,IU881.row_spec]

theorem drop_stream (M : Model.{u}) : Stream (reals M) (dropRow M) := by
  refine ⟨fun v => (rvTailTape (RV.view v)).v,fun r => (TailTape M _).sub,fun i => ?_⟩
  apply (real_bit (TailRowAddr i)).on_chart ((V.const i.v).mem (rvTailTape (RV.view (V.root M))).v)
  intro x
  change Real M at x
  change M.mem _ x.v ↔ M.mem _ (TailTape M (view M x.v)).v
  rw [view_eq,←IU821FO.bit_one,←IU821FO.bit_one,tailRowTape_bits]

theorem stream_back {f : M.obj → M.obj} (s : Stream (reals M) f)
    {W E : M.obj} (w : Native M W) (e : Native M E) : Native M (back M W f E) := by
  have a := stream_native s e
  have b := real_native a.1 a.2
  have h : back M W f E = TapeMeet M W (back M (IU882.C M) f E) := by
    apply M.ext
    intro x
    rw [tapeMeet_spec,back_spec s.defn,back_spec s.defn]
    exact ⟨fun k => ⟨k.1,native_event w x k.1,k.2⟩,fun k => ⟨k.1,k.2.2⟩⟩
  rw [h]
  exact borel_meet w b

def tile (M : Model.{u}) (U V : M.obj) :=
  back M (back M (IU882.C M) (dropRow M) V) (lead M) U

theorem tile_spec (U V z : M.obj) :
    M.mem z (tile M U V) ↔ M.mem z (IU882.C M) ∧ M.mem (lead M z) U ∧ M.mem (dropRow M z) V := by
  rw [tile,back_spec (lead_stream M).defn,back_spec (drop_stream M).defn,and_assoc]
  exact and_congr_right fun _ => and_comm

theorem tile_flip (U V : M.obj) :
    tile M U V = back M (back M (IU882.C M) (lead M) U) (dropRow M) V := by
  apply M.ext
  intro z
  rw [tile_spec,back_spec (drop_stream M).defn,back_spec (lead_stream M).defn,and_assoc]

theorem tile_native {U V : M.obj} (u : Native M U) (v : Native M V) : Native M (tile M U V) :=
  stream_back (lead_stream M) (stream_back (drop_stream M) (actualBorel_sigma M).2.1 v) u

theorem physical_tile (V : M.obj) (n : N M) (x : Real M) :
    tile M (TapeCylinder M n x) V = PhysicalRectangle M V n x := by
  apply M.ext
  intro z
  rw [tile_spec,physicalRectangle_spec,tapeCylinder_spec,lead,view_eq,
    and_iff_right ((IU882.C_spec _).mpr ⟨_,rfl⟩)]
  rfl

theorem native_add {μ E F G : M.obj} (m : BorelProbability M μ)
    (f : Native M F) (g : Native M G)
    (e : ∀ x, M.mem x E ↔ M.mem x F ∨ M.mem x G)
    (d : ∀ x, ¬(M.mem x F ∧ M.mem x G)) :
    read M μ E = CutAdd M (read M μ F) (read M μ G) := by
  have a := M.ext E (TapeUnion M F G) fun x => (e x).trans (tapeUnion_spec _ _ x).symm
  rw [a]
  exact probability_add_two m f g d

theorem child_spec (n b : N M) (x : Real M) (z : M.obj) :
    M.mem z (TapeCylinder M (S n) (ChildTape M x n b)) ↔
      M.mem z (TapeCylinder M n x) ∧ bit (view M z) n = bool b := by
  have sym (i : N M) (r t : Real M) : TapePrefix M i r t ↔ TapePrefix M i t r :=
    ⟨fun a j h => (a j h).symm,fun a j h => (a j h).symm⟩
  rw [tapeCylinder_spec,tapeCylinder_spec,sym (S n),tape_prefix_to_child,sym n,and_assoc]

theorem child_sum {μ : M.obj} (m : BorelProbability M μ)
    {P : M.obj → M.obj} (f : M.obj → M.obj) (r : M.obj → Prop)
    (h : ∀ n x z, M.mem z (P (TapeCylinder M n x)) ↔ r z ∧ M.mem (f z) (TapeCylinder M n x))
    (a : ∀ n x, Native M (P (TapeCylinder M n x))) (n : N M) (x : Real M) :
    read M μ (P (TapeCylinder M n x)) =
      CutAdd M (read M μ (P (TapeCylinder M (S n) (ChildTape M x n 0))))
        (read M μ (P (TapeCylinder M (S n) (ChildTape M x n 1)))) := by
  apply native_add m (a _ _) (a _ _)
  · intro z
    simp only [h,child_spec,b0,b1,←and_or_left]
    exact ⟨fun t => ⟨t.1,t.2,two_bits _ _⟩,fun t => ⟨t.1,t.2.1⟩⟩
  intro z
  simp only [h,child_spec,b0,b1]
  exact fun e => nz (e.2.2.2.symm.trans e.1.2.2)

end IU8101.FO.Probability
