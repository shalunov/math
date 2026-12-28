import ProfilesCharts1636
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

theorem full (v : ScaleAt V T) (a : Adec V) (l : Records.GoodAlphabet V m' L) (E : V.obj) :
    ∃ (J : GroupCode V) (w : Cosets.Layer J), V.AtMost J.carrier V.omegaTwo ∧
      m'.Legal w ∧ m'.Models w L E ∧ m'.Realizes L E w := by
  obtain ⟨D,g,j,b,h⟩ := universal_at_lambda v
  obtain ⟨H,t,d,gen,f,k⟩ := compressed v a l g j b E
  obtain ⟨Y,z,q,u,p⟩ := bounded f b k.generators
  obtain ⟨Z,⟨r⟩⟩ := Cosets.restrict z
  have i : V.sub Z.carrier Y := fun x e => by
    let y : Point Z := ⟨x,e⟩
    have m : V.mem (r.val y).v Y := r.mem y
    rw [r.inc] at m
    exact m
  apply SortKind.to_full v (Cut.layer r u) (IU16410.ZFCModel.trans (sub_bound i) q)
    (Cut.legal r u k.legal) (Cut.models r u k.model)
  intro G s e o n
  obtain ⟨c,b⟩ := s.central.embed n h
  obtain ⟨w,rw'⟩ := k.covers G s c e o n
  have inc (x) : part H Y (w.val x) := by
    obtain ⟨y,m,t⟩ := rw' x
    exact t.symm ▸ p _ m
  exact (Cut.pull r u w inc).charts b (Cut.faithful r u f)

theorem groups (v : ScaleAt V T) (a : Adec V) : PositiveGroup V.toSets := by
  intro E n
  obtain ⟨_,t,b,_,h,e⟩ := full (m':=.group) (L:=V.two) v a rfl E
  exact SortKind.group_case t b h e n

theorem rings (v : ScaleAt V T) (a : Adec V) : PositiveRing V.toSets := by
  intro A B o L l E n
  obtain ⟨_,t,b,r,h,e⟩ := full (m':=.ring) (L:=L) v a l E
  exact SortKind.ring_case t b h r e l n
end Profiles
end Interval
end IU1636.Relative
