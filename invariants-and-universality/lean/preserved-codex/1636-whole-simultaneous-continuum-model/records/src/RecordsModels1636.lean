import RecordsLayer1636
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
namespace Records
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
open Stitch
variable {D' : GroupCode V} {m' : SortKind} {s' : Cosets.Layer G}
open Expansion
variable {c' : Character s'.K D'} {u' : Coding s' c' X}

namespace Bundle
variable (C : Bundle V m' I) (proofs : ∀ i, V.mem i I → Pass D' m' L E i)
include proofs

theorem full (x) (b : V.mem x C.H.carrier) : V.Map x I (world D') := by
  obtain ⟨_,m⟩ := C.domain.map b
  refine ⟨m.1,fun i a => ⟨?_,(m.2 _ a).2⟩⟩
  rw [←ev_map m a]
  exact (proofs i a).1 _ (C.domain.atSlot b a)

omit proofs in theorem restrict_map {Y : V.obj} (a : V.mem i I) (u : V.Map x Y (world D'))
    (w : V.Map y Y C.H.carrier) (h : ∀ j, V.mem j Y → V.ev x j = V.ev (V.ev y j) i) :
    V.Map x Y (Xs V i) := by
  refine ⟨u.1,fun j e => ⟨?_,(u.2 _ e).2⟩⟩
  rw [←ev_map u e,h _ e]
  exact C.domain.atSlot (ev_mem w e) a

theorem models (l : GoodAlphabet V m' L) : m'.Models (C.layer proofs) L E := by
  intro n p j k e q u v y r w h
  apply C.domain.ext (ev_mem h.1 u) (ev_mem h.1 v)
  intro i a
  have step (b) (c : V.mem b L) (x z) (f : V.mem x C.H.carrier) (g : V.mem z C.H.carrier) :
      V.ev (m'.op (C.layer proofs) b x z) i = eval V i b (V.ev x i) (V.ev z i) := by
    obtain ⟨x,rfl⟩ := Rings.all _ f
    obtain ⟨z,rfl⟩ := Rings.all _ g
    rw [m'.at_point]
    exact C.atTerm proofs l a c x z
  obtain ⟨s,d,t⟩ := Equations.project_map a (C.full proofs) w
  obtain ⟨g,m,z⟩ := Equations.project_map a (C.full proofs) h.1
  have b := C.restrict_map a d w t
  have c := C.restrict_map a m h.1 z
  have r' : Equations.Reads V L (Xs V i) (O V i) (eval V i) s g n p := by
    refine ⟨c,?_⟩
    intro j hj
    rw [z _ hj]
    rcases h.2 j hj with ⟨l',e'⟩|⟨v',w',l',e'⟩|⟨k',x',y',l',f',g',q',e'⟩
    · exact .inl ⟨l',by rw [e',C.unit _ a]⟩
    · exact .inr (.inl ⟨v',w',l',by rw [e',t _ w']⟩)
    have α := V.omega_ord.2.1 _ q.1 _ hj _ f'
    have β := V.omega_ord.2.1 _ q.1 _ hj _ g'
    exact .inr (.inr ⟨k',x',y',l',f',g',q',by
      rw [e',z _ α,z _ β,step k' l' _ _ (ev_mem h.1 α) (ev_mem h.1 β)]⟩)
  exact (z _ u).symm.trans (((proofs i a).2.2.2.2.2.2 _ _ _ _ e q u v _ _ b r').trans (z _ v))
end Bundle
end Records
end Interval
end IU1636.Relative
