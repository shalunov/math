import ProfilesTest1636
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

def paint (s : Cosets.Layer G) (c : Character s.K D') (x y : Point G) :=
  V.ordered (unary s c x) (V.ordered (c.val (s.br x y)).v (c.val ⁅x,y⁆).v)

theorem paintDF (s : Cosets.Layer G) (c : Character s.K D') {x y : 𝒳 → Point G}
    (a : DG 𝒞 x) (b : DG 𝒞 y) : DF 𝒞 (fun z => paint s c (x z) (y z)) :=
  (unaryD s c a).ordered ((c.df (s.df a b)).val.ordered (c.df (((a.mul b).mul a.inv).mul b.inv)).val)

theorem read_color (u : paint s' c' x' y' = paint t' d' a' b') :
    unary s' c' x' = unary t' d' a' ∧ c'.val (s'.br x' y') = d'.val (t'.br a' b') ∧
      c'.val ⁅x',y'⁆ = d'.val ⁅a',b'⁆ := by
  obtain ⟨h,e⟩ := ordered_inj (M:=V) u
  obtain ⟨a,b⟩ := ordered_inj (M:=V) e
  exact ⟨h,Point.ext a,Point.ext b⟩

def Colors (D : GroupCode V) (Y : V.obj) :=
  ∀ (G : GroupCode V) (s : Cosets.Layer G) (c : Character s.K D) x y,
    V.mem (paint s c x y) Y

theorem colors (v : ScaleAt V T) (b : V.AtMost D'.carrier V.omegaTwo) :
    ∃ Y, Colors D' Y ∧ V.AtMost Y V.omegaTwo := by
  let X := cross V V.two D'.carrier
  obtain ⟨Y,h⟩ := V.map_space V.omega X
  have y : V.AtMost Y V.omegaTwo := by
    have bx := cross_low (bit_bound (inf_two V)) b
    have p := cross_low (sub_bound (inf_sub (inf_two V))) bx
    apply small_sets (omegaInf V) (IU16410.ZFCModel.trans p (sym_bound v.2.1))
      _ (inf_two V) (IU16410.small_of_equinum v.2.1)
    intro z m
    have r := (h _).mp m
    refine ⟨?_,graph_size r⟩
    intro u a
    obtain ⟨i,t,rfl⟩ := r.1 _ a
    exact pair_mem t (r.2 _ t).1
  refine ⟨_,?_,cross_low y (cross_low b b)⟩
  intro G s c i j
  exact pair_mem ((h _).mpr (vector (α:=sequence s c i) (sequenceD s c i)
    (fun _ _ => slot_mem _ _ _))) (pair_mem (Point.mem _) (Point.mem _))

structure Reads (s : Cosets.Layer G) (c : Character s.K D') (δ : V.obj → V.obj → V.obj) (f : V.obj) : Prop where
  map : V.Map f G.carrier (Labelled.Tags V)
  inj : V.InjOn f G.carrier
  color : ∀ x y : Point G, δ (V.ev f x.v) (V.ev f y.v) = paint s c x y

def Universal (D : GroupCode V) (δ : V.obj → V.obj → V.obj) :=
  Binary V δ ∧ ∀ (G : GroupCode V) (s : Cosets.Layer G) (c : Character s.K D),
    V.AtMost G.carrier V.omegaTwo → ∃ f, Reads s c δ f

theorem decode (v : ScaleAt V T) (a : Adec V) (b : V.AtMost D'.carrier V.omegaTwo) :
    ∃ δ, Universal D' δ := by
  obtain ⟨_,B,F,u,k⟩ := a
  obtain ⟨Y,y,c⟩ := colors v b
  obtain ⟨M,h⟩ := Labelled.decoder u k c
  refine ⟨_,h.df,?_⟩
  intro G s d p
  obtain ⟨f,l,t,e⟩ := h.read _ p (fun i j => paint s d (Point.read G i) (Point.read G j))
    (fun i j => paintDF s d (DG.read i) (DG.read j)) (fun _ _ _ _ => y _ _ _ _ _)
  exact ⟨f,l,t,fun i j => by simpa only [Point.read_v] using e _ _ i.mem j.mem⟩
end Profiles
end Interval
end IU1636.Relative
