import ProfilesDecoder1636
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

abbrev Idx (V : ZFCModel.{0}) := Labelled.Tags V
abbrev Grid (V : ZFCModel.{0}) := cross V (Idx V) (Idx V)

def Fits (s : Cosets.Layer G) (c : Character s.K D') (δ : V.obj → V.obj → V.obj)
    (i j : V.obj) (x y : Point G) :=
  δ i i = paint s c x x ∧ δ j j = paint s c y y ∧
  δ i j = paint s c x y ∧ δ j i = paint s c y x

theorem fitsD {x y : 𝒳 → Point G} {u v : 𝒳 → V.obj}
    (b : Binary V δ) (a : DF 𝒞 u) (d : DF 𝒞 v) (s : Cosets.Layer G) (c : Character s.K D')
    (p : DG 𝒞 x) (q : DG 𝒞 y) : DP 𝒞 (fun t => Fits s c δ (u t) (v t) (x t) (y t)) :=
  (DP.eq (b a a) (paintDF s c p p)).both ((DP.eq (b d d) (paintDF s c q q)).both
    ((DP.eq (b a d) (paintDF s c p q)).both (DP.eq (b d a) (paintDF s c q p))))

structure Chosen (t : Cosets.Layer H) (d : Character t.K D') (δ : V.obj → V.obj → V.obj) where
  f : V.obj
  rank : V.obj
  rank_map : V.Map rank (Idx V) V.omegaTwo
  inj : V.InjOn rank (Idx V)
  binary : Binary V δ
  pick : ∀ i j, V.mem i (Idx V) → V.mem j (Idx V) →
    (∃ x y, Fits t d δ i j x y) → Fits t d δ i j
      (Point.read H (π₀ V (V.ev f (V.ordered i j)))) (Point.read H (π₁ V (V.ev f (V.ordered i j))))

theorem choose (t : Cosets.Layer H) (d : Character t.K D') (b : Binary V δ) :
    Nonempty (Chosen t d δ) := by
  let R i y := Fits t d δ (π₀ V i) (π₁ V i) (Point.read H (π₀ V y)) (Point.read H (π₁ V y))
  obtain ⟨f,m,u⟩ := totalize (R:=R) (by
    exact fitsD b (fieldDF _ false DF.here1) (fieldDF _ true DF.here1) t d
      (DG.read (fieldDF _ false (DF.here _))) (DG.read (fieldDF _ true (DF.here _))))
    (Grid V) (cross V H.carrier H.carrier) (pair_mem H.unit_mem H.unit_mem)
  obtain ⟨r,k,h⟩ := tags_low V
  refine ⟨f,r,k,h,b,?_⟩
  rintro i j a z ⟨x,y,v⟩
  have p : V.mem (V.ordered i j) (Grid V) := pair_mem a z
  have g := u _ p ⟨_,pair_mem x.mem y.mem,by
    simp only [R,π₀_pair,π₁_pair,Point.read_v];exact v⟩
  simp only [R,π₀_pair,π₁_pair] at g
  rwa [ev_map m p]
end Profiles
end Interval
end IU1636.Relative
