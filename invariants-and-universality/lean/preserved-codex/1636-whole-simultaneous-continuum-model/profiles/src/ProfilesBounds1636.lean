import ProfilesQuotient1636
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
variable {N' : GroupCode V} {s'' : Cosets.Layer Z'} {d'' : Character s''.K D'}
variable {m' : SortKind}

theorem center_low (c : Faithful d') (b : V.AtMost D'.carrier V.omegaTwo) :
    ∃ X, V.sub X H.carrier ∧ V.AtMost X V.omegaTwo ∧ ∀ x, t'.K x → V.mem x.v X := by
  obtain ⟨Z,⟨r⟩⟩ := Cosets.restrict t'.central.sub
  obtain ⟨f,p,h⟩ := V.func Z.carrier D'.carrier (fun x => (d'.val (Point.read H x)).v)
    (d'.df (DG.read (DF.input _))).val (fun _ _ => Point.mem _)
  refine ⟨Z.carrier,r.sub,IU16410.ZFCModel.trans ⟨f,p,?_⟩ b,fun x => (r.image x).mpr⟩
  intro x y a g u
  rw [←ev_map p a,←ev_map p g,h _ a,h _ g] at u
  let i : Point H := ⟨x,r.sub _ a⟩
  let j : Point H := ⟨y,r.sub _ g⟩
  change (d'.val (Point.read H i.v)).v = (d'.val (Point.read H j.v)).v at u
  rw [Point.read_v,Point.read_v] at u
  exact congrArg Point.v (c i j ((r.image i).mp a) ((r.image j).mp g) (Point.ext u))

open IU16410.Construct (small_closure image_iff)

theorem bounded {gen : V.obj → Point H} (c : Faithful d') (b : V.AtMost D'.carrier V.omegaTwo)
    (h : Internal gen) :
    ∃ Y, Cyclic.Group (part H Y) ∧ V.AtMost Y V.omegaTwo ∧ Included t'.K (part H Y) ∧
      ∀ i, V.mem i (Idx V) → part H Y (gen i) := by
  obtain ⟨X,u,v,e⟩ := center_low c b
  obtain ⟨U,p,q⟩ := image_family (φ:=fun i => (gen i).v) h (Idx V)
  have j : V.sub (join V X U) H.carrier := by
    intro x a
    rcases (join_iff _ _ _ _).mp a with w | w
    · exact u _ w
    obtain ⟨_,_,rfl⟩ := (p x).mp w
    exact Point.mem _
  let μ x y := (Point.read H x * Point.read H y).v
  let ι (x _ : V.obj) := ((Point.read H x)⁻¹).v
  have f : Binary V μ := fun a z => ((DG.read a).mul (DG.read z)).val
  have g : Binary V ι := fun a _ => (DG.read a).inv.val
  obtain ⟨Y,_,r,k,l⟩ := small_closure f g j (inf_two V)
    (join_bound (inf_two V) v (IU16410.ZFCModel.trans q (tags_low V)))
  have i : Included t'.K (part H Y) :=
    fun x a => r _ ((join_iff _ _ _ _).mpr (.inl (e x a)))
  refine ⟨Y,⟨partD _ _,i _ t'.central.sub.one,?_,?_⟩,l,i,fun x a =>
    r _ ((join_iff _ _ _ _).mpr (.inr ((p _).mpr ⟨_,a,rfl⟩)))⟩
  · intro x y a z
    apply k
    rw [IU16410.Construct.step,join_iff,join_iff]
    exact .inr (.inl ((image_iff f _).mpr ⟨(x*y).mem,x.v,y.v,a,z,by simp only [μ,Point.read_v]⟩))
  intro x a
  apply k
  rw [IU16410.Construct.step,join_iff,join_iff]
  exact .inr (.inr ((image_iff g _).mpr ⟨(x⁻¹).mem,x.v,x.v,a,a,by simp only [ι,Point.read_v]⟩))

end Profiles
end Interval
end IU1636.Relative
