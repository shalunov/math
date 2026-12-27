import IU891MixtureDomain
import IU891NullAvoidance
import IU891OppositeTest
import IU881Fubini
import J821Masks

/-! The mask and oracle tape are the actual even and odd subarrays.
Program zero is the fixed fallback for a mask with no set position. -/
open IU823FO IU881 IU881.Freeze
open IU862.Native.Bridge (bits bits_spec encode encode_binary encode_decode
  decode decode_encode binary_iff vEncode vDecode)
open IU.SmallTests (MapTo Get Word Probability BorelSet NullBorel OuterNull
  PositiveAt Cylinder DiffSet)
open IU892Transfer (FullOn ReadsWords Push Pre)
noncomputable section
namespace IU891.Timed.Mixture
universe u
attribute [local instance] IU891.Timed.structureOf
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 5500
variable {M : Model.{u}} {μ ν A D f g w x y t : M.obj} {e : N M}
variable {b z v : Real M} {Γ : Type u} {Δ : Ctx M Γ} {r s : Γ → Real M}

def program (z : Real M) := IU821FO.minim fun i : N M => M.mem i.v z.v

theorem programV (h : RV Δ r) : Num Δ (fun a => program (r a)) :=
  IU821FO.minD (P:=fun a i => M.mem i.v (r a).v)
    ((Num.norm (V.last Δ)).v.mem h.v.up)

theorem program_default (h : ∀ i : N M, ¬ M.mem i.v z.v) : program z = 0 := by
  symm
  apply (pick_iff _ _ _).mpr
  exact .inr ⟨rfl,fun ⟨i,p,_⟩ => h i p.1⟩

theorem program_eq (p : M.mem e.v z.v) (q : ∀ i : N M, i < e → ¬ M.mem i.v z.v) :
    program z = e := by
  have h : Machine.Smallest (fun i : N M => M.mem i.v z.v) e := ⟨p,q⟩
  exact pick_spec h fun _ t => t.eq h

def run (b z v : Real M) := downReal M (join b v) (program z)

def sample (b z : Real M) := run b (frontTape z) (backTape z)

theorem runV (b : Real M) (u : RV Δ r) (v : RV Δ s) :
    RV Δ (fun a => run b (r a) (s a)) :=
  downV (joinV (RV.const b) v) (programV u)

theorem sampleV (b : Real M) (v : RV Δ r) : RV Δ (fun a => sample b (r a)) :=
  runV b (selectV (ev_in M) v) (selectV (odd_in M) v)

def onBits (p : Real M → Real M) :=
  graphOn M (bits M) (fun x => encode (p (decode M x)))

theorem onBits_spec (p : Real M → Real M)
    (d : RV (base M) (fun x => p (decode M x))) :
    MapTo (onBits p) (bits M) (bits M) ∧ ∀ z, Get (onBits p) (encode z) (encode (p z)) := by
  refine ⟨map_iff.mpr (maps_graph (vEncode d) (fun _ _ => bit_mem _)),fun z => ?_⟩
  apply get_iff.mpr
  exact (mem_graph _ (vEncode d) _).mpr ⟨_,bit_mem z,by rw [decode_encode]⟩

theorem sample_graph (b : Real M) : MapTo (onBits (sample b)) (bits M) (bits M) ∧
    ∀ z, Get (onBits (sample b)) (encode z) (encode (sample b z)) :=
  onBits_spec (sample b) (sampleV b (vDecode (V.root M)))

theorem projections (M : Model.{u}) :
    MapTo (onBits (backTape (M:=M))) (bits M) (bits M) ∧
    ∀ y z, M.mem y (bits M) → M.mem z (bits M) →
      ∃ r, M.mem r (bits M) ∧ Get (onBits frontTape) r y ∧ Get (onBits backTape) r z := by
  have a := onBits_spec frontTape (selectV (ev_in M) (vDecode (V.root M)))
  have b := onBits_spec backTape (selectV (odd_in M) (vDecode (V.root M)))
  refine ⟨b.1,fun y z hy hz => ?_⟩
  obtain ⟨u,rfl⟩ := binary_iff.mp ((bits_spec _).mp hy)
  obtain ⟨v,rfl⟩ := binary_iff.mp ((bits_spec _).mp hz)
  exact ⟨_,bit_mem (join u v),by simpa only [front_join] using a.2 (join u v),
    by simpa only [back_join] using b.2 (join u v)⟩

end IU891.Timed.Mixture
