import HeisenbergRows1636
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
namespace Heisenberg
open IU16410 (Sets GroupCode Point DG)
open scoped Classical
open BorelHosts (Reads Family Event)
open Discrete (Bits Standard constant)
variable {𝒳 : Type} {𝒞 : V.Ctx 𝒳}
variable {α β γ : V.obj → V.obj} {δ : V.obj → V.obj → V.obj}
variable {ρ σ : V.obj → Prop} {ψ : V.obj → V.obj → Prop}
open Charts Sparse Fold Exponents
variable {G H D' : GroupCode V}
variable {P' : Presentation V X} {Q' : Presentation V Y} {R' : Presentation V U}
open Cyclic
variable {C : Circle V} {n' j' : V.N}
variable {x' y' : Point G} {z' : Point H}  {i' k' : V.N}
variable {P₁ : Presentation V G.carrier} {P₂ : Presentation V H.carrier}
  {P₃ : Presentation V D'.carrier} {N g h u v : V.obj}
open scoped commutatorElement
open Cosets
variable {T' W' : GroupCode V} {D : GroupCode V}
variable {b' : Bilinear G G D} {u' v' w' : Point D}
variable {A' : Twist b'} {K' : Point G → Prop} {c' : Character K' D}
variable {L' : Cube D G.carrier} {m' : Bilinear G G D}

variable (L' : Cube D G.carrier)
theorem respects (a : Abelian D) (s : Basis (whole G) I) (x : Point G) (z : Point L'.H)
    (r : Row L' b' f I x z) : Summands.Compatible x z := by
  intro k e
  let q : Arrow G D := ⟨fun y => L'.get z y.v,fun h => L'.df (DG.const _ _) h.val,r.1⟩
  have p : Included (part G I) (fun y => power (q.val y) k = 1) := by
    intro y t
    change power (L'.get z y.v) _ = _
    rw [r.2 _ t]
    exact sliced b' f x y k (.inl e)
  apply L'.ext
  intro i t
  rw [L'.repeat_at t,L'.one t]
  exact hull_le (Cosets.Arrow.pull q (torsion a k)) p ⟨_,t⟩ (s.2.2.2 _ True.intro)

theorem assign_rows (a : Abelian G) (d : Abelian D) (s : Basis (whole G) I)
    (b : Bilinear G G D) (f : V.obj) :
    ∃ q : Arrow G L'.H, ∀ x, part G I x → Row L' b f I x (q.val x) := by
  obtain ⟨r,h⟩ := V.defineRel G.carrier L'.H.carrier
    (fun x z => Row L' b f I (Point.read G x) (Point.read L'.H z))
    (rowD L' b f I (DG.read DF.here1) (DG.read (DF.here _)))
  obtain ⟨g,m,t⟩ := select h (fun x _ => by
    obtain ⟨z,e⟩ := rows L' a d s b f (Point.read G x)
    exact ⟨z.v,z.mem,by rw [Point.read_v];exact e⟩)
  let φ (x : Point G) := Point.read L'.H (V.ev g x.v)
  have e (x : Point G) : Row L' b f I x (φ x) := by
    unfold φ
    rw [ev_map m x.mem]
    simpa only [Point.read_v] using t _ x.mem
  obtain ⟨q,u⟩ := Summands.assign a L'.swap s (φ:=φ)
    (fun v => DG.read ((DF.const _ _).ev v.val)) (fun x _ => respects L' d s x _ (e x))
  exact ⟨q,fun x l => by rw [u _ l];exact e x⟩

theorem triangular (a : Abelian G) (d : Abelian D) (s : Basis (whole G) I)
    (b : Bilinear G G D) (f : V.obj) :
    ∃ w : Bilinear G G D, ∀ x y, part G I x → part G I y → w.val x y = slice b f x y := by
  obtain ⟨C⟩ := Exponents.cube d G.carrier
  obtain ⟨q,u⟩ := assign_rows C a d s b f
  have t (x) : Linear C (q.val x) := hull_le (Cosets.Arrow.pull q (linear C d))
    (fun y h => (u y h).1) _ (s.2.2.2 x True.intro)
  exact ⟨⟨fun x y => C.get (q.val x) y.v,fun x y => C.df (q.df x) y.val,
    fun x y z => by rw [q.times,C.times z.mem],t⟩,fun _ _ h i => (u _ h).2 _ i⟩

end Heisenberg
end Interval
end IU1636.Relative
