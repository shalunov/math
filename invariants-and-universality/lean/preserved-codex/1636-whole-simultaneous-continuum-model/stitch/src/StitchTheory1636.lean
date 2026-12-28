import StitchTerms1636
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
namespace Stitch
open IU16410 (Sets GroupCode Point DG)
open scoped Classical
open Exponents
variable {G H : GroupCode V} {𝒳 : Type} {𝒞 : V.Ctx 𝒳}
variable {a' b' c' x' y' z' : Point G} {i' j' k' l' : V.N}
variable {B' C' K' : Point G → Prop} {T' : Circle V}
open Cyclic
open Cosets
open scoped commutatorElement
variable {R' S' F' L' P' : Point G → Point H → Prop} {u' v' w' : Point H}

namespace SortKind
variable {s : Cosets.Layer G} {t : Cosets.Layer H} {q' : Cosets.Quot K' H} {m : SortKind}

theorem descend (p : Image.Factors s q') (h : m.Models s L E) : m.Models (Image.layer p) L E := by
  obtain ⟨f,r,v⟩ := V.func G.carrier H.carrier (fun x => (q'.val (Point.read G x)).v)
    (q'.df (DG.read (DF.input _))).val (fun _ _ => Point.mem _)
  obtain ⟨I,g,u⟩ := V.func H.carrier G.carrier (fun y => (q'.sectionAt (Point.read H y)).v)
    (q'.lift_df (DG.read (DF.input _))).val (fun _ _ => Point.mem _)
  have a (x : Point G) : V.ev f x.v = (q'.val x).v := by rw [v _ x.mem,Point.read_v]
  have b (y : Point H) : V.ev I y.v = (q'.sectionAt y).v := by rw [u _ y.mem,Point.read_v]
  have l : Balance.Image V L G.carrier G.id H.carrier H.id f I (m.op s) (m.op (Image.layer p)) := by
    refine ⟨⟨r,g,?_⟩,m.ternary s,G.unit_mem,m.closed s L,
      (a 1).trans (congrArg Point.v q'.toArrow.one),?_⟩
    · intro y k
      exact (congrArg (V.ev f) (b ⟨_,k⟩)).trans ((a _).trans (congrArg Point.v (q'.back ⟨y,k⟩)))
    intro i x y _ w z
    let j : Point G := ⟨x,w⟩
    let k : Point G := ⟨y,z⟩
    change V.ev f (m.op s i j.v k.v) = m.op (Image.layer p) i (V.ev f j.v) (V.ev f k.v)
    rw [m.at_point,a,a,a,m.at_point]
    exact congrArg Point.v (m.natural s (Image.layer p) q'.toArrow (fun _ _ => (p.eq _ _).symm) i j k)
  exact l.equations h

def Legal (m : SortKind) (s : Cosets.Layer G) :=
  match m with
  | group => ∀ x y : Point G, s.br x y = ⁅x,y⁆
  | ring => Abelian G

theorem image_legal (p : Image.Factors s q') (h : m.Legal s) : m.Legal (Image.layer p) := by
  cases m
  · intro a b
    obtain ⟨x,rfl⟩ := q'.onto a
    obtain ⟨y,rfl⟩ := q'.onto b
    exact (p.eq x y).trans ((congrArg q'.val (h x y)).trans (q'.comm _ _))
  intro a b
  obtain ⟨x,rfl⟩ := q'.onto a
  obtain ⟨y,rfl⟩ := q'.onto b
  rw [←q'.times,←q'.times,h x y]

theorem power_legal (C : Power G I) (h : m.Legal s) : m.Legal (C.layer s) := by
  cases m
  · intro x y
    apply C.ext
    intro i e
    exact (C.br_at s e x y).trans ((h _ _).trans (C.comm e x y).symm)
  intro x y
  apply C.ext
  intro i e
  rw [C.times e,C.times e,h _ _]

theorem reduce (v : ScaleAt V T) (b : V.AtMost H.carrier V.omegaTwo) (u : m.Legal t)
    (h : m.Models t L E) :
    ∃ (J : GroupCode V) (w : Cosets.Layer J), V.AtMost J.carrier V.omegaTwo ∧ m.Legal w ∧
      m.Models w L E ∧ ∀ (G : GroupCode V) (s : Cosets.Layer G), Charts s t → Embeds s w := by
  obtain ⟨C,J,q,l,e⟩ := extend_all t v b
  exact ⟨J,_,l,image_legal (C.factor q t) (power_legal C u),
    descend (C.factor q t) (m.power_models t C h),e⟩
end SortKind
end Stitch
end Interval
end IU1636.Relative
