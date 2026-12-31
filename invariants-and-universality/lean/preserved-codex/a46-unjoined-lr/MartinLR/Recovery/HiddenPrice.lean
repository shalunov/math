import MartinLR.Recovery.SliceWeights
open IU16410 IU823FO IU821FO IU8111 IU8114
open FirstJump.Minima.Internal FirstJump.Internal.Shifted
open Classical RR.Internal Reading
noncomputable section
namespace MartinLR.Recovery.Hidden
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 3400000
set_option maxRecDepth 4600
variable {x y z r s t b m c U V W : Real M} {i j k n w : N M}
variable {P Q : Real M → Prop} {F G : N M → Real M → Prop}
variable {X Y : Γ → Real M} {I J K : Γ → N M}

open Rounding FirstJump.Coding.Internal
open FirstJump.Majorants.Internal.L2 (list)
open Listing.Lottery.Shift.Energy (ind ind_mass indM point measured_in)
variable {f g : Fn M} {a e d l p q u v N₀ B : N M}
variable {L Q₀ : Γ → N M}
open Signed
variable {H : N M → Real M → N M → Fn M} {m₀ : N M}

theorem accum_grows (a : Inside f) (e : i ≤ j) : accum f i ≤ accum f j := by
  obtain ⟨u,rfl⟩ := apart e
  rw [offset_sum a]
  exact leP ..

theorem weight_mono (a : GridDef H) (d q j : N M) (t : i ≤ k) :
    weights H d i q j ≤ weights H d k q j := by
  let w := historyAt H d
  have u (m) : Inside (stack H d w m q j) := graph_exists (stackD a (Num.const _)
    (Num.const _) (Num.const _) (Num.const _) (Num.const _) (Num.norm (V.root M)))
  apply sum_le (u i) (u k)
  intro e _
  apply accum_grows _ t
  exact graph_exists (changeD a (Num.const _) (Num.const _) (Num.const _) (Num.const _)
    (Num.norm (V.root M)) (Num.const _))

theorem subtotal_mono (a : GridDef H) (d q j : N M) (t : i ≤ k) :
    subtotal H d i q j ≤ subtotal H d k q j := by
  have u (m) := row_in (weightedD (weights_in a d m (depth q)) (bucket_in q)) j
  apply sum_le (u i) (u k)
  intro l _
  unfold weighted
  split
  · exact weight_mono a _ _ _ t
  exact refl _

def FailsAt (H : N M → Real M → N M → Fn M) (d : N M) := Recurrent (Large H d)

theorem failsD (a : GridDef H) : ChoiceDef M (FailsAt H) := by
  intro Γ A d x v u
  apply D.exN
  apply D.exN
  apply D.allN
  let m := (Num.norm (V.last A)).up.up
  let n := (Num.norm (V.last A.up)).up
  let k := Num.norm (V.last A.up.up)
  exact (n.le k).imp (largeD a v.up.up.up m k u.up.up.up)

theorem fails_bound (ad : AD M) (a : Majorant H) (d : N M) :
    Thin (FailsAt H d) (S (S (ev d))) := by
  apply recurrent_price (B:=Large H d) ad (fun m k x => largeD a.internal (Num.const _) m k x)
  · intro i j e k x u
    exact tll u (stretch_mono _ (subtotal_mono a.internal d k _ e))
  exact large_price a d

def Controlled (H : N M → Real M → N M → Fn M) (d : N M) (h : Real M) :=
  ∀ m r, ∃ k, r ≤ k ∧ stretch (subtotal H d m k (address k h)) d ≤ pow (denom H d k)

theorem safe {h : Real M} (a : ¬FailsAt H d h) : Controlled H d h := by
  intro m r
  apply Classical.byContradiction
  intro v
  exact a ⟨m,r,fun k p => (total _ _).resolve_left (fun z => v ⟨k,p,z⟩)⟩

/-- A single budgeted test gives the same eventual starting depth
for every point of each closed piece. F can contain every distance cut
and P any further conull internal restriction. -/
theorem compact_pieces (ad : AD M) (a : Majorant H) (l : ChoiceDef M F)
    (r : Region M P) (e : AE P) :
    ∃ U : Real M, Budget U ∧ ∀ j, UniformRows F (Kept U j) ∧
      ∀ h, Kept U j h → P h ∧ ∀ d, S (S (S j)) ≤ d → Controlled H d h := by
  have b (d) : Thin (FailsAt H d) (S d) :=
    thin_mono (fails_bound ad a d) (monoS (ll (leP ..) (le_of_lt (next _))))
  obtain ⟨U,v,q⟩ := good_pieces ad l (failsD a.internal) b r e
  exact ⟨U,v,fun j => ⟨(q j).1,fun h t => ⟨((q j).2 h t).1,
    fun d y => safe (((q j).2 h t).2 d y)⟩⟩⟩
end MartinLR.Recovery.Hidden
