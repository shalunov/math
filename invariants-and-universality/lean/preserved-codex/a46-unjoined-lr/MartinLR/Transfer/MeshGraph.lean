import MartinLR.Transfer.ArrayFit

/-! The limit condition is the literal integral graph. Each row has
the weights of all completions of its output prefix. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
set_option maxHeartbeats 360000
set_option maxRecDepth 5000
open FirstJump.AttainmentInternal FirstJump.Minima.Internal
open RR.Internal (Positive bounded_stage)
open Computes


open MartinLR.Grid RR.Internal.Cubical BitOrder
namespace CDF
variable {c x z u v n m j : N M} {f : Fn M} {a b y t r : Real M}

namespace Kernel
variable {k l T r s i h : N M} {H : N M → Fn M} {g : Fn M}
  {I J K L : Γ → N M}

namespace Mesh
variable {b m w a : N M} {F : Γ → Fn M} {W X : Γ → N M}

variable {Z Y : Γ → Real M} {R B : Real M} {d : N M}

structure Regular (h n : N M) (f : Fn M) : Prop where
  defined : Inside f
  pos : ∀ i, i<volume (pow n) h → 0<f i
  ratio : ∀ i, i<volume (pow n) h → ∀ j, j<volume (pow n) h → f i≤3*f j

theorem Regular.layer_ratio (t : Regular h n f) (a : i≤h)
    (q : w<volume (pow n) i) (r : j<volume (pow n) i) :
    layer h (pow n) f i w≤3*layer h (pow n) f i j := by
  let c := volume (pow n) (IU823FO.cut h i)
  have d := t.defined
  unfold layer Grid.block
  rw [←sum_lmul _ (shift_in d (j*c))]
  apply sigma_mono (shift_in d _) (fnProd (inside_const _) (shift_in d _))
  intro k v
  have b := index_lt q v
  have x := index_lt r v
  unfold c at b x
  rw [←vol_add,restore a] at b x
  exact t.ratio _ b _ x

theorem below (_s : i<h) (l : j<pow n) (B : Real M) :
    pack n B i*pow n+j<volume (pow n) (S i) := by
  rw [size_s]
  exact index_lt (size n B i) l

def rowLaw (t : Regular h n f) (B : Real M) (v : i<h) : Steps M where
  depth := n
  w := node h n f B i
  valid := shift_in (layer_in _ _ t.defined _) _
  pos _ l := layer_pos t.defined (pow_pos _) t.pos (Sle.mpr v) (below v l B)
  ratio _ l _ r := t.layer_ratio (Sle.mpr v) (below v l B) (below v r B)

theorem holds_iff (t : Regular h n f) (v : i<h) :
    held h n f R B k i ↔ (rowLaw t B v).holds (n+k) (lane i R) (lane i B) := by
  have q : IU823FO.cut (n+k) n=k := cut_plus _ _
  unfold Steps.holds Steps.table
  change _ ↔ n≤n+k → Cell _ (flat (pow n) (pow (IU823FO.cut (n+k) n)) _) _ _
  rw [q]
  exact ⟨fun u _ => u,fun u => u (leP _ _)⟩

theorem restrict (t : Regular h n f) (a : l≤k)
    (p : AtMesh h n f R B k) : AtMesh h n f R B l :=
  fun i v => (holds_iff t v).mpr
    ((rowLaw t B v).restrict (monoR _ a) ((holds_iff t v).mp (p i v)))

theorem graph_iff (t : Regular h n f) :
    Exact h n f R B ↔ ∀ i, ∀ v : i<h,
      Integral (rowLaw t B v).law (lane i R) (lane i B) := by
  constructor
  · intro q i v s b
    obtain ⟨k,rfl⟩ := apart (show n≤s from b)
    exact (holds_iff t v).mp (q k i v) (leP _ _)
  exact fun q k i v => (holds_iff t v).mpr (fun a => q i v _ a)

theorem signed_regular {E : N M → Prop} (e : LocalPred M E) (p : 2≤d)
    (g : Tilt.Heights (tally E (volume (pow n) h))
      (tally (Charge.no E) (volume (pow n) h)) (volume (pow n) h) d u v) :
    Regular h n (Charge.weight E u v) := by
  let m := volume (pow n) h
  have s := Charge.split e m
  obtain ⟨a,b⟩ := Tilt.pos s (vol_pos (pow_pos _) h) p g
  have z := Tilt.bounded s p g
  simp only [←Counting.mul_eq,Limit.mul_bridge] at z
  change m*d≤2*u ∧ m*d≤2*v ∧ 2*u≤3*(m*d) ∧ 2*v≤3*(m*d) at z
  refine ⟨Charge.weightD e u v,fun _ _ => ?_,fun i _ j _ => ?_⟩
  · unfold Charge.weight
    split <;> assumption
  have low (i) : m*d≤2*Charge.weight E u v i := by
    unfold Charge.weight
    split
    · exact z.1
    exact z.2.1
  have high (i) : 2*Charge.weight E u v i≤3*(m*d) := by
    unfold Charge.weight
    split
    · exact z.2.2.1
    exact z.2.2.2
  apply dropL (show (0:N M)<2 from ltS.mpr (zle _))
  rw [show 2*(3*Charge.weight E u v j)=3*(2*Charge.weight E u v j) by grind]
  exact ll (high _) (mul_lle 3 (low _))

end Mesh
end Kernel
end CDF
end MartinLR.Transfer
