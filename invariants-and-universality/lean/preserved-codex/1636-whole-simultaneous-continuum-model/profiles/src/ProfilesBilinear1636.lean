import ProfilesPairs1636
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
noncomputable section
namespace IU1636.Relative
open IU16410 (ZFCModel ordered_inj)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing
open IU16410.Construct (join join_iff join_bound collect collect_df collect_iff)
open IU1634 IU1634.Native IU1634.Native.Lock IU1634.Native.Canvas
open IU1634.Native.Canvas.System
open IU1634.Native.Face (totalize)
variable {V : ZFCModel.{0}} {P Q : Poset V} {G : Set V.obj}
  {X Y Z A B C D S T R k K o p q r a b f i j x y t : V.obj}
namespace Interval
open IU1634.Native.Palette (pair_of)
open Face (Within)
variable {U W F L M H I J E w z n m d e : V.obj}
namespace Profiles
open IU16410 (Sets GroupCode Point DG)
open scoped Classical commutatorElement
open Cyclic Cosets Exponents Stitch
open Records (Operator Internal)
open Labelled (Tags Decoder tags_low)
variable {G H D' Z' : GroupCode V} {𝒳 : Type} {𝒞 : V.Ctx 𝒳}
variable {x' y' z' : Point G} {a' b' : Point H} {i' j' : V.N}
variable {s' : Cosets.Layer G} {t' : Cosets.Layer H}
variable {c' : Character s'.K D'} {d' : Character t'.K D'}
variable {δ : V.obj → V.obj → V.obj}

namespace Chosen
variable {u : Chosen t' d' δ} {C : Stitch.Power H (Grid V)} {A' : Point H → Point H → Point H}
    {z : Point C.H}

def Resolved (t : Cosets.Layer H) (d : Character t.K D') (A : Point H → Point H → Point H) :=
  ∀ x y z w, paint t d x y = paint t d z w → d.val (A x y) = d.val (A z w)

theorem evaluate (d : u.Double C i j A' z)
    (a : V.mem i (Idx V)) (b : V.mem j (Idx V)) (v : Fits t' d' δ i j a' b')
    (r : Resolved t' d' A') (g : Abelian D') (op : Operator D' (Grid V)) :
    (u.character C g op).val z = d'.val (A' a' b') := by
  rcases u.linear a b with h|h|h
  · subst j
    have p : Single t' d' δ i (fun x => A' x x) (d'.val (A' a' b')) :=
      ⟨d.1 _,fun _ t => r _ _ _ _ (t.symm.trans v.2.2.1)⟩
    exact single_sum a v.1 p d.2.2 g op
  · have e := u.use_pair a b h v
    rw [double_sum d a b e g op]
    exact r _ _ _ _ (e.2.2.2.1.symm.trans v.2.2.1)
  have e := u.use_pair b a h (a':=b') (b':=a') ⟨v.2.1,v.1,v.2.2.2,v.2.2.1⟩
  rw [double_sum d.flip b a e g op]
  exact r _ _ _ _ (e.2.2.2.2.symm.trans v.2.2.1)

variable (u C)
theorem bracket (i j : V.obj) : u.Double C i j t'.br ((C.layer t').br (u.gen C i) (u.gen C j)) := by
  refine ⟨t'.unit,t'.zero,?_⟩
  intro p q a b
  exact (C.br_at t' (pair_mem a b) _ _).trans (congrArg₂ t'.br (u.eval C a b i) (u.eval C a b j))
theorem comm (i j : V.obj) :
    u.Double C i j (fun x y => ⁅x,y⁆) ⁅u.gen C i,u.gen C j⁆ := by
  refine ⟨commutatorElement_one_right,commutatorElement_one_left,?_⟩
  intro p q a b
  rw [C.comm (pair_mem a b),u.eval C a b,u.eval C a b]

variable {u C}
theorem preserve (a : V.mem i (Idx V)) (b : V.mem j (Idx V)) (v : Fits t' d' δ i j a' b')
    (u : Chosen t' d' δ) (C : Stitch.Power H (Grid V)) (g : Abelian D') (op : Operator D' (Grid V)) :
    (u.character C g op).val ((C.layer t').br (u.gen C i) (u.gen C j)) = d'.val (t'.br a' b') ∧
    (u.character C g op).val ⁅u.gen C i,u.gen C j⁆ = d'.val ⁅a',b'⁆ :=
  ⟨evaluate (u.bracket C i j) a b v (fun _ _ _ _ h => (read_color h).2.1) g op,
    evaluate (u.comm C i j) a b v (fun _ _ _ _ h => (read_color h).2.2) g op⟩
end Chosen
end Profiles
end Interval
end IU1636.Relative
