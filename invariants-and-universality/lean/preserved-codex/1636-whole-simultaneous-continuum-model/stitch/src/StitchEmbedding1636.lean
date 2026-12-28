import StitchSequence1636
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

variable {s : Cosets.Layer G} {t : Cosets.Layer H} {J' : GroupCode V}

def Embeds (s : Cosets.Layer G) (t : Cosets.Layer H) :=
  ∃ f, ∃ m : IU16410.Embedding G H f, ∀ x y,
    (Arrow.ofMap m.1).val (s.br x y) = t.br ((Arrow.ofMap m.1).val x) ((Arrow.ofMap m.1).val y)

theorem of_total (h : Along s t (fun _ => True) R') : Embeds s t := by
  obtain ⟨f,m,p⟩ := h.plane.inject h.formula h.single h.inj (fun x => h.covers x trivial)
  have e (x) : R' x ((Arrow.ofMap m.1).val x) := by
    have a := p x
    rw [ev_map m.1.1 x.mem] at a
    change R' x (Point.read H ((Arrow.ofMap m.1).val x).v) at a
    rwa [Point.read_v] at a
  exact ⟨_,m,fun x y => h.plane.equal h.single (e _) (h.product _ _ _ _ (e x) (e y))⟩

theorem embed_sequence (a : Exhaustion s.K A B) (C : Power H V.omega)
    (q' : Cosets.Quot C.null J') (v : ∀ n : V.N, ∃ R, Along s t (part G (V.ev A n.val)) R) :
    Embeds s (C.target q' t) := by
  obtain ⟨f,_,l⟩ := choose v
  apply of_total (R':=C.limit q' f)
  refine ⟨C.formula q' f G,Power.plane l q',Power.single l q',Power.inj l q',?_,Power.matched l q'⟩
  intro x _
  obtain ⟨w,m,n,b⟩ := realize_row a l x
  exact ⟨_,⟨w,(C.carrier _).mpr m⟩,rfl,n,b⟩

theorem Power.bound (C : Power H V.omega) (v : ScaleAt V T) (h : V.AtMost H.carrier V.omegaTwo) :
    V.AtMost C.H.carrier V.omegaTwo := by
  obtain ⟨X,d⟩ := V.cartesian V.omega H.carrier
  have b := product_low d (inf_two V) (sub_bound (inf_sub (inf_two V))) h
  apply small_sets (omegaInf V) (IU16410.ZFCModel.trans b (sym_bound v.2.1))
    _ (inf_two V) (IU16410.small_of_equinum v.2.1)
  intro x a
  have m := (C.carrier _).mp a
  refine ⟨?_,graph_size m⟩
  intro z p
  obtain ⟨i,u,rfl⟩ := m.1 _ p
  exact (d _).mpr ⟨_,_,u,(m.2 _ u).1,rfl⟩

def Charts (s : Cosets.Layer G) (t : Cosets.Layer H) :=
  ∀ P B, Stage s.K P B → ∃ F S, Match s t F S ∧ Included s.K (Defined F) ∧ Included B (Defined S)

theorem extend_all (t : Cosets.Layer H) (v : ScaleAt V T) (h : V.AtMost H.carrier V.omegaTwo) :
    ∃ (C : Power H V.omega) (J : GroupCode V) (q' : Cosets.Quot C.null J),
      V.AtMost J.carrier V.omegaTwo ∧
      ∀ (G : GroupCode V) (s : Cosets.Layer G), Charts s t → Embeds s (C.target q' t) := by
  obtain ⟨C⟩ := make_power H V.omega
  obtain ⟨J,b,⟨q⟩⟩ := C.normal.quotient
  refine ⟨C,J,q,IU16410.ZFCModel.trans b (C.bound v h),?_⟩
  intro G s g
  obtain ⟨A,B,w⟩ := s.central.stages
  apply embed_sequence w C q
  intro n
  obtain ⟨_,_,m,c,e⟩ := g _ _ (w.stages n)
  exact ⟨_,m.along (w.stages n) c e⟩
end Stitch
end Interval
end IU1636.Relative
