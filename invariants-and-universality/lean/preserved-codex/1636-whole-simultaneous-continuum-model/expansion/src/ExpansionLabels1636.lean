import ExpansionOmission1636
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
variable {U W F L M H I J E N u w z n m d e : V.obj}
namespace Expansion
open Multiplication Language
open IU16410 (Sets)
variable {μ ν : V.obj → V.obj → V.obj → V.obj} {v : V.obj}

/-- L is the common operation alphabet. K is empty for a nonunital
ring, and otherwise is the given field. -/
def Alphabet (V : Sets.{0}) (K L : V.obj) :=
  ∀ l, V.mem l L ↔ l = V.empty ∨ l = V.one ∨ l = V.two ∨
    ∃ k, V.mem k K ∧ l = V.ordered V.empty k

def Field (V : Sets.{0}) (K A B o e : V.obj) :=
  Table V K A ∧ Table V K B ∧ V.mem o K ∧ V.mem e K ∧ ¬ o = e ∧
  (∀ x, V.mem x K → V.productAt A x o = x ∧ V.productAt B x e = x ∧
    (∃ y, V.mem y K ∧ V.productAt A x y = o) ∧
    (¬x = o → ∃ y, V.mem y K ∧ V.productAt B x y = e)) ∧
  (∀ x y, V.mem x K → V.mem y K → V.productAt A x y = V.productAt A y x ∧
    V.productAt B x y = V.productAt B y x) ∧
  ∀ x y z, V.mem x K → V.mem y K → V.mem z K →
    V.productAt A (V.productAt A x y) z = V.productAt A x (V.productAt A y z) ∧
    V.productAt B (V.productAt B x y) z = V.productAt B x (V.productAt B y z) ∧
    V.productAt B x (V.productAt A y z) = V.productAt A (V.productAt B x y) (V.productAt B x z)

def Ground (V : Sets.{0}) (K A B e : V.obj) :=
  K = V.empty ∨ ∃ o, Field V K A B o e

theorem field_closed (a : Table V.toSets K A) (p : V.mem x K) (q : V.mem y K) :
    V.mem (V.productAt A x y) K := ((table_map.mp a).2 _ (pair_mem p q)).1

theorem tables_of (g : Ground V.toSets K A B e) (p : V.mem x K) :
    Table V.toSets K A ∧ Table V.toSets K B := by
  rcases g with rfl|⟨o,h⟩
  · exact (V.laws.empty_spec _ p).elim
  exact ⟨h.1,h.2.1⟩

theorem alphabet (V : ZFCModel.{0}) (K : V.obj) : ∃ L, Alphabet V.toSets K L := by
  obtain ⟨S,s,_⟩ := image_family (V:=V) (φ:=fun k => V.ordered V.empty k)
    (fun a => (DF.const _ _).ordered a) K
  refine ⟨join V (V.pair V.empty V.one) (join V (V.singleton V.two) S),fun l => ?_⟩
  rw [join_iff,join_iff,V.laws.pair_spec,V.singleton_iff_mem,s,or_assoc]
  apply or_congr Iff.rfl
  apply or_congr Iff.rfl
  apply or_congr Iff.rfl
  exact exists_congr fun _ => and_congr Iff.rfl eq_comm

theorem alphabet_low (u : Alphabet V.toSets K L) (b : V.AtMost K V.omegaTwo) :
    V.AtMost L V.omegaTwo := by
  obtain ⟨S,s,m⟩ := image_family (V:=V) (φ:=fun k => V.ordered V.empty k)
    (fun a => (DF.const _ _).ordered a) K
  have z (x) := finite_low (V.finite_single x) (inf_two V)
  apply IU16410.ZFCModel.trans _ (join_bound (inf_two V) (z V.empty) (join_bound (inf_two V)
    (z V.one) (join_bound (inf_two V) (z V.two) (IU16410.ZFCModel.trans m b))))
  apply sub_bound
  intro l hl
  rw [join_iff,join_iff,join_iff,V.singleton_iff_mem,V.singleton_iff_mem,V.singleton_iff_mem,s]
  rcases (u _).mp hl with t|t|t|⟨k,p,t⟩
  · exact .inl t
  · exact .inr (.inl t)
  · exact .inr (.inr (.inl t))
  exact .inr (.inr (.inr ⟨k,p,t.symm⟩))

end Expansion
end Interval
end IU1636.Relative
