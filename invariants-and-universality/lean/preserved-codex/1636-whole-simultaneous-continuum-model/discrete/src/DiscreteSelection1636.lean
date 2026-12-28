import DiscreteDiagrams1636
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
  {X Y Z A B C D S T R k K o p q r a b f l i j x y t : V.obj}
namespace Interval
open IU1634.Native.Palette (pair_of)
open Face (Within)
variable {U W F L M H I J E u w z n m d e : V.obj}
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

def Places (V : ZFCModel.{0}) (X M Y F f : V.obj) :=
  V.Map f X Y ∧ (∀ x y, V.mem x X → V.mem y X → V.ev f x = V.ev f y → x=y) ∧ ∀ x y, V.mem x X → V.mem y X →
    V.ev f (V.ev M (V.ordered x y)) = V.ev F (V.ordered (V.ev f x) (V.ev f y))

theorem places_iff (m : Table V.toSets X M) (t : Table V.toSets Y F) :
    Places V X M Y F f ↔ Preserves V.toSets X M Y F f ∧ V.InjOn f X := by
  have e {x y} (a : V.Map f X Y) (b : V.mem x X) (c : V.mem y X) :
      (V.ev f (V.ev M (V.ordered x y)) = V.ev F (V.ordered (V.ev f x) (V.ev f y))) ↔
        V.app f (V.productAt M x y) = V.productAt F (V.app f x) (V.app f y) := by
    rw [ev_map (table_map.mp m) (pair_mem b c),ev_map a ((table_map.mp m).2 _ (pair_mem b c)).1,
      ev_map a b,ev_map a c,ev_map (table_map.mp t) (pair_mem (a.2 _ b).1 (a.2 _ c).1)]
    rfl
  exact ⟨fun ⟨a,j,u⟩ => ⟨⟨a,fun _ _ b c => (e a b c).mp (u _ _ b c)⟩, fun x y h k v => j _ _ h k (by rw [ev_map a h,ev_map a k,v])⟩,
    fun ⟨⟨a,u⟩,j⟩ => ⟨a,fun _ _ b c => ev_inj a j b c,fun _ _ b c => (e a b c).mpr (u _ _ b c)⟩⟩

theorem Diagram.table (u : Diagram V.toSets A S X M s d p) (a : V.mem i S) :
    Table V.toSets (V.app X i) (V.app M i) := by
  obtain ⟨_,_,c⟩ := (u.2.2.2.2.2.1 _ a).2
  exact c.1.1

theorem Diagram.pair (u : Diagram V.toSets A S X M s d p) (a : V.mem i S)
    (b : V.mem x (V.app X i)) (c : V.mem y (V.app X i)) :
    V.mem (V.productAt (V.app M i) x y) (V.app X i) :=
  ((table_map.mp (u.table a)).2 _ (pair_mem b c)).1

theorem choose_labels (u : Diagram V.toSets A S X M s d p) (a : Accepts V.toSets Y F)
    (t : Table V.toSets Y F) :
    ∃ R, Total V.toSets S R ∧ ∀ i, V.mem i S →
      Preserves V.toSets (V.app X i) (V.app M i) Y F (V.app R i) ∧
      V.InjOn (V.app R i) (V.app X i) := by
  obtain ⟨B,m⟩ := u.1
  obtain ⟨r,w⟩ := V.defineRel S (V.power (cross V (V.sUnion B) Y))
    (fun i f => Places V (V.ev X i) (V.ev M i) Y F f) (by unfold Places;cells1634)
  obtain ⟨R,c,v⟩ := select w (fun i b => by
    obtain ⟨l,o,J,h⟩ := u.2.2.2.2.2.1 _ b
    obtain ⟨f,fm,j,e⟩ := a _ _ _ _ h l
    refine ⟨f,(V.laws.power_spec _ _).mpr ?_,?_⟩
    · intro z k
      obtain ⟨x,d,rfl⟩ := fm.1 _ k
      exact pair_mem ((V.laws.union_spec _ _).mpr ⟨_,(m.2 _ b).1,d⟩) (fm.2 _ d).1
    rw [u.1.eq b,u.2.1.eq b]
    exact (places_iff (u.table b) t).mpr ⟨⟨fm,e⟩,j⟩)
  refine ⟨_,⟨_,c⟩,fun i b => ?_⟩
  have h := v i b
  rw [u.1.eq b,u.2.1.eq b] at h
  exact (places_iff (u.table b) t).mp h

theorem initial_map (u : Diagram V.toSets A S X M s d p) (l : Bundle V.toSets S X L)
    (a : Accepts V.toSets Y F) (t : Table V.toSets Y F) :
    ∃ h, Placed V.toSets S X M L Y F h := by
  obtain ⟨R,c,v⟩ := choose_labels u a t
  obtain ⟨h,m,w⟩ := V.func L Y (fun t => V.ev (V.ev R (π₀ V t)) (π₁ V t)) (by cells1634)
    (fun t a => by
      obtain ⟨i,x,b,d,rfl⟩ := (l t).mp a
      rw [π₀_pair,π₁_pair,c.eq b]
      exact ev_mem (v i b).1.1 d)
  have k (i x) (b : V.mem i S) (d : V.mem x (V.app X i)) :
      V.app h (V.ordered i x) = V.app (V.app R i) x := by
    rw [←ev_map m (cell l b d),w _ (cell l b d),π₀_pair,π₁_pair,c.eq b,ev_map (v i b).1.1 d]
  refine ⟨h,m,fun i b x y e g => ?_⟩
  rw [k _ _ b e,k _ _ b g,k _ _ b (u.pair b e g)]
  exact ⟨(v i b).2 _ _ e g,(v i b).1.2 _ _ e g⟩

end Discrete
end Interval
end IU1636.Relative
