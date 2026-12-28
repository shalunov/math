import DiscreteEvaluationMap1636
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

/-- A family of maps indexed by S with a common bound on the codomains. -/
def Listed (V : Sets.{0}) (S f U : V.obj) := V.Map f S U
def Total (V : Sets.{0}) (S f : V.obj) := ∃ U, Listed V S f U

def Bundle (V : Sets.{0}) (S X L : V.obj) :=
  ∀ t, V.mem t L ↔ ∃ i x, V.mem i S ∧ V.mem x (V.app X i) ∧ t = V.ordered i x

def Preserves (V : Sets.{0}) (X M Y N f : V.obj) :=
  V.Map f X Y ∧ ∀ x y, V.mem x X → V.mem y X →
    V.app f (V.productAt M x y) = V.productAt N (V.app f x) (V.app f y)

def Diagram (V : Sets.{0}) (A S X M s d p : V.obj) :=
  Total V S X ∧ Total V S M ∧ V.Map s A S ∧ V.Map d A S ∧ Total V A p ∧
  (∀ i, V.mem i S → V.AtMost (V.app X i) (V.power V.omega) ∧
    ∃ o J, AbelianOn V (V.app X i) (V.app M i) o J) ∧
  ∀ a, V.mem a A → Preserves V (V.app X (V.app s a)) (V.app M (V.app s a))
    (V.app X (V.app d a)) (V.app M (V.app d a)) (V.app p a)

def Placed (V : Sets.{0}) (S X M L Y F h : V.obj) :=
  V.Map h L Y ∧ ∀ i, V.mem i S → ∀ x y, V.mem x (V.app X i) → V.mem y (V.app X i) →
    (V.app h (V.ordered i x) = V.app h (V.ordered i y) → x = y) ∧
    V.app h (V.ordered i (V.productAt (V.app M i) x y)) =
      V.productAt F (V.app h (V.ordered i x)) (V.app h (V.ordered i y))

def Commutes (V : Sets.{0}) (A X s d p T h : V.obj) :=
  ∀ a, V.mem a A → ∀ x, V.mem x (V.app X (V.app s a)) →
    V.app h (V.ordered (V.app d a) (V.app (V.app p a) x)) =
      V.app (V.app T a) (V.app h (V.ordered (V.app s a) x))

/-- Every sort has the same host. The shifts are chosen before any incidences or guest maps. -/
def Cycles (V : Sets.{0}) :=
  ∀ A, V.AtMost A V.omega →
    ∃ Y F o J K T, StandardAbelian V Y F o J K ∧ Total V A T ∧
      (∀ a, V.mem a A → Unary V Y K (V.app T a) ∧ Preserves V Y F Y F (V.app T a)) ∧
      ∀ S X M s d p, V.AtMost S V.omega → Diagram V A S X M s d p →
        ∃ L h, Bundle V S X L ∧ Placed V S X M L Y F h ∧ Commutes V A X s d p T h

theorem bundle (u : Total V.toSets S X) : ∃ L, Bundle V.toSets S X L := by
  obtain ⟨B,b⟩ := u
  obtain ⟨L,e⟩ := V.defineSet (cross V S (V.sUnion B))
    (fun t => V.mem (π₁ V t) (V.ev X (π₀ V t))) (by cells1634)
  refine ⟨L,fun t => ?_⟩
  rw [e]
  constructor
  · rintro ⟨h,v⟩
    obtain ⟨i,x,a,_,rfl⟩ := (cross_spec V _ _ _).mp h
    rw [π₀_pair,π₁_pair,ev_map b a] at v
    exact ⟨i,x,a,v,rfl⟩
  rintro ⟨i,x,a,v,rfl⟩
  exact ⟨pair_mem a ((V.laws.union_spec _ _).mpr ⟨_,(b.2 _ a).1,v⟩),
    by rw [π₀_pair,π₁_pair,ev_map b a];exact v⟩

theorem cell (l : Bundle V.toSets S X L) (a : V.mem i S) (v : V.mem x (V.app X i)) :
    V.mem (V.ordered i x) L := (l _).mpr ⟨_,_,a,v,rfl⟩

theorem Total.eq (d : Total V.toSets S X) (a : V.mem i S) : V.ev X i = V.app X i :=
  ev_map d.choose_spec a

end Discrete
end Interval
end IU1636.Relative
