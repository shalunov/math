import DiscreteLinear1636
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

structure Records (P : Words V A) (G : GroupCode V) (S X M s d p L : V.obj) where
  u : Diagram V.toSets A S X M s d p
  l : Bundle V.toSets S X L
  b : V.obj
  z : Placed V.toSets S X M L G.carrier G.mul (V.ev b V.empty)
  maps : ∀ ⦃w⦄, V.mem w P.W → V.Map (V.ev b w) L G.carrier
  linear : ∀ ⦃w⦄, V.mem w P.W → Linear V S X M G.mul (V.ev b w)
  move : ∀ ⦃a w⦄, V.mem a A → V.mem w P.W →
    V.ev b (P.push a w) = next V s d p G.id L a (V.ev b w)

theorem records (P : Words V A) (G : GroupCode V) (u : Diagram V.toSets A S X M s d p)
    (l : Bundle V.toSets S X L) (v : Accepts V.toSets G.carrier G.mul) :
    Nonempty (Records P G S X M s d p L) := by
  obtain ⟨h,t⟩ := initial_map u l v (Conjugation.native G).1
  obtain ⟨B,f⟩ := V.map_space L G.carrier
  obtain ⟨Q,e⟩ := V.defineSet B _ (linearDP S X M G.mul)
  let D : Action V A := {
    X:=Q,zero:=h,step:=next V s d p G.id L,df:=nextDF V s d p G.id L
    mem:=(e _).mpr ⟨(f _).mpr t.1,u.linear_first l (Conjugation.native G).1 t⟩
    closed:=fun a x j k => by
      obtain ⟨m,w⟩ := (e _).mp k
      have n := (f _).mp m
      exact (e _).mpr ⟨(f _).mpr (u.closed l j n G.unit_mem),u.linear_next l G j n w⟩ }
  obtain ⟨b,m,i,c⟩ := Action.run P D
  exact ⟨u,l,b,by rw [i];exact t,fun _ a => (f _).mp ((e _).mp (ev_mem m a)).1,
    fun _ a => ((e _).mp (ev_mem m a)).2,fun _ _ => c _ _⟩

namespace Records
variable (R : Records P' G S X M s d p L)

abbrev val (t w) := point G (V.ev R.b w) t

theorem value (e : V.mem t L) (k : V.mem w P'.W) :
    (R.val t w).v = V.ev (V.ev R.b w) t := point_v (R.maps k) e

theorem faithful (j : V.mem i S) (b : V.mem x (V.app X i)) (c : V.mem y (V.app X i))
    (t : R.val (V.ordered i x) V.empty = R.val (V.ordered i y) V.empty) : x = y := by
  apply (R.z.2 _ j _ _ b c).1
  have h := congrArg Point.v t
  rw [R.value (cell R.l j b) P'.nil,R.value (cell R.l j c) P'.nil,ev_map R.z.1 (cell R.l j b),
    ev_map R.z.1 (cell R.l j c)] at h
  exact h

theorem product (j : V.mem i S) (b : V.mem x (V.app X i)) (c : V.mem y (V.app X i))
    (k : V.mem w P'.W) :
    R.val (V.ordered i (V.productAt (V.app M i) x y)) w =
      R.val (V.ordered i x) w * R.val (V.ordered i y) w := by
  apply Point.ext
  change _ = G.prod (R.val (V.ordered i x) w).v (R.val (V.ordered i y) w).v
  have f := cell R.l j b
  have g := cell R.l j c
  rw [R.value (cell R.l j (R.u.pair j b c)) k,R.value f k,R.value g k,
    R.u.linear_iff.mp (R.linear k) _ j _ _ b c,
    ev_map (table_map.mp (Conjugation.native G).1) (pair_mem (ev_mem (R.maps k) f) (ev_mem (R.maps k) g))]
  rfl

theorem across (e : V.mem a A) (k : V.mem w P'.W) (b : V.mem x (V.app X (V.app s a))) :
    R.val (V.ordered (V.app s a) x) (P'.push a w) =
      R.val (V.ordered (V.app d a) (V.app (V.app p a) x)) w := by
  have j := (R.u.src.2 _ e).1
  unfold val point
  rw [R.move e k,R.u.next_at R.l e (R.maps k) G.unit_mem j b,ite_eq_left rfl,ev_map (R.u.act e).1 b]

end Records

end Discrete
end Interval
end IU1636.Relative
