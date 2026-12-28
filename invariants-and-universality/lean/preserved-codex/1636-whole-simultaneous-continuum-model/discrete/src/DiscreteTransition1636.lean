import DiscreteSelection1636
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
namespace Discrete
open Multiplication Language Expansion
open IU16410 (Sets GroupCode Point DG)
open scoped Classical
open Exponents
open BorelHosts (Family Event)
variable {G H : GroupCode V} {𝒳 : Type} {𝒞 : V.Ctx 𝒳}
variable {D' : Tree V} {T' : Circle V}
variable {g h v R' S' : V.obj}
variable {P' : Words V A}
variable {μ : V.obj → V.obj → V.obj}
variable {s N : V.obj}

def edge (V : ZFCModel.{0}) (s d p o a h t : V.obj) :=
  if π₀ V t = V.ev s a then V.ev h (V.ordered (V.ev d a) (V.ev (V.ev p a) (π₁ V t))) else o

def next (V : ZFCModel.{0}) (s d p o L a h : V.obj) :=
  vec V L (edge V s d p o a h)

theorem edgeDF (V : ZFCModel.{0}) (s d p o : V.obj) {𝒞 : V.Ctx 𝒳} {a h t : 𝒳 → V.obj}
    (b : DF 𝒞 a) (u : DF 𝒞 h) (r : DF 𝒞 t) : DF 𝒞 (fun z => edge V s d p o (a z) (h z) (t z)) :=
  branch (DP.eq (fieldDF V false r.up) ((DF.const _ s).ev b.up))
    (u.ev (((DF.const _ d).ev b).ordered (((DF.const _ p).ev b).ev (fieldDF V true r))))
    (DF.const _ o)

theorem edgeFn (V : ZFCModel.{0}) (s d p o a h : V.obj) : InternalFn V (edge V s d p o a h) :=
  fun r => edgeDF V _ _ _ _ (DF.const _ _) (DF.const _ _) r

theorem nextDF (V : ZFCModel.{0}) (s d p o L : V.obj) : Binary V (next V s d p o L) := by
  intro _ _ a h b u
  exact vectorsDF (φ:=fun z t => edge V s d p o (a z) (h z) t) (fun _ => edgeFn _ _ _ _ _ _ _)
    (edgeDF V s d p o b.up.up u.up.up (DF.here _))

namespace Diagram
variable (u : Diagram V.toSets A S X M s d p) (l : Bundle V.toSets S X L)
theorem src (u : Diagram V.toSets A S X M s d p) : V.Map s A S := u.2.2.1
theorem dst (u : Diagram V.toSets A S X M s d p) : V.Map d A S := u.2.2.2.1
theorem act (u : Diagram V.toSets A S X M s d p) (e : V.mem a A) :
    Preserves V.toSets (V.app X (V.app s a)) (V.app M (V.app s a))
      (V.app X (V.app d a)) (V.app M (V.app d a)) (V.app p a) := u.2.2.2.2.2.2 _ e

include u in
theorem edge_at (e : V.mem a A) (i x o h : V.obj) :
    edge V s d p o a h (V.ordered i x) =
      if i = V.app s a then V.ev h (V.ordered (V.app d a) (V.ev (V.app p a) x)) else o := by
  rw [edge,π₀_pair,π₁_pair,ev_map u.src e,ev_map u.dst e,u.2.2.2.2.1.eq e]

include u l in
theorem moved (e : V.mem a A) (b : V.mem x (V.app X (V.app s a))) :
    V.mem (V.ordered (V.app d a) (V.ev (V.app p a) x)) L :=
  cell l (u.dst.2 _ e).1 (ev_mem (u.act e).1 b)

include u l in
theorem edge_mem (e : V.mem a A) (m : V.Map h L Y) (v : V.mem o Y) (t) (a' : V.mem t L) :
    V.mem (edge V s d p o a h t) Y := by
  obtain ⟨i,x,_,b,rfl⟩ := (l _).mp a'
  rw [u.edge_at e]
  split
  · rename_i g
    subst i
    exact ev_mem m (u.moved l e b)
  exact v

include u l in
theorem closed (e : V.mem a A) (m : V.Map h L Y) (v : V.mem o Y) :
    V.Map (next V s d p o L a h) L Y :=
  vector (edgeFn _ _ _ _ _ _ _) (u.edge_mem l e m v)

include u l in
theorem next_at (e : V.mem a A) (m : V.Map h L Y) (v : V.mem o Y) (a' : V.mem i S)
    (b : V.mem x (V.app X i)) :
    V.ev (next V s d p o L a h) (V.ordered i x) =
      if i = V.app s a then V.ev h (V.ordered (V.app d a) (V.ev (V.app p a) x)) else o :=
  (read (edgeFn _ _ _ _ _ _ _) (u.edge_mem l e m v) (cell l a' b)).trans (u.edge_at e _ _ _ _)

end Diagram

end Discrete
end Interval
end IU1636.Relative
