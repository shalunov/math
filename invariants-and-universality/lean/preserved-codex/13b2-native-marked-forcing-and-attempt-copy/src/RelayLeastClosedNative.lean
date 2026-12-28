import RelayFactorElementaryNative
import WeftClosureFormula

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 7500000

open IU16410 IU16410.ZFCModel IU13B1.Large
open IU13B2.Dyadic.InternalTree.SyntaxAll

namespace IU13B2.Dyadic.InternalTree.Loom

variable {V : ZFCModel.{0}} {n X Y U B : V.obj}

theorem full_product_is_closed {H : V.obj}
    (c : codes V n X U) (d : codes V n Y B) (p : V.Product (V.power U) (V.power B) H) :
    Closed V n X Y U B H := by
  have pair D E (di : V.sub D U) (ei : V.sub E B) : V.atPair H D E :=
    (p _).mpr ⟨D,E,(V.laws.power_spec _ _).mpr di,(V.laws.power_spec _ _).mpr ei,rfl⟩
  constructor
  · intro i j ni nj D E q
    exact q.elim (fun a => pair D E (fun x h => ((a.1 _).mp h).1) (fun x h => ((a.2 _).mp h).1))
      (fun a => pair D E (fun x h => ((a.1 _).mp h).1) (fun x h => ((a.2 _).mp h).1))
  · intro D E _ P Q l r
    exact pair P Q (fun x h => ((l _).mp h).1) (fun x h => ((r _).mp h).1)
  · intro D E P Q de pq L R l r
    obtain ⟨d',e',dp,ep,eq⟩ := (p _).mp de
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) eq
    exact pair L R (fun x h => ((V.laws.power_spec _ _).mp dp) _ ((l _).mp h).1)
      (fun x h => ((V.laws.power_spec _ _).mp ep) _ ((r _).mp h).1)
  · intro i ni D E _ P Q l r
    refine pair P Q ?_ ?_
    · intro x h
      obtain ⟨t,_,m,_,_⟩ := (l _).mp h
      exact (c _).mpr m
    · intro x h
      obtain ⟨t,_,m,_,_⟩ := (r _).mp h
      exact (d _).mpr m

/-- The original least simultaneous formula-relation algebra is one
actual set in the model, including all its internal tuples. -/
theorem actual_least_closed_family
    (c : codes V n X U) (d : codes V n Y B) :
    ∃ H, Closed V n X Y U B H ∧
      (∀ D E, V.atPair H D E ↔ ∀ K, Closed V n X Y U B K → V.atPair K D E) := by
  obtain ⟨P,prod⟩ := V.cartesian (V.power U) (V.power B)
  have pc := full_product_is_closed c d prod
  have definable : V.D (fun s => ∃ D E, s 0 = V.ordered D E ∧
    ∀ K, ClosedTable V (s 1) (s 2) (s 3) (s 4) (s 5) K → V.atPair K D E) := by
    have form : Uniform (fun M s => ∃ D E, s 0 = M.ordered D E ∧
      ∀ K, ClosedTable M (s 1) (s 2) (s 3) (s 4) (s 5) K → M.atPair K D E) := by
      repeat first | apply table_form | apply entryF | apply pairF | apply toF | apply con | apply allF | apply exF
    obtain ⟨φ,φ₀⟩ := form
    exact ⟨φ,φ₀ V⟩
  obtain ⟨H,h⟩ := V.cut P (push n (push X (push Y (push U (V.env B))))) _ definable
  change ∀ t, V.mem t H ↔ V.mem t P ∧ ∃ D E, t = V.ordered D E ∧
    ∀ K, ClosedTable V n X Y U B K → V.atPair K D E at h
  have hr D E : V.atPair H D E ↔ ∀ K, Closed V n X Y U B K → V.atPair K D E := by
    change V.mem (V.ordered D E) H ↔ _
    constructor
    · intro hh
      obtain ⟨_,D',E',eq,all⟩ := (h _).mp hh
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) eq
      exact fun K cl => all _ ((table_closed c d).mpr cl)
    · intro all
      exact (h _).mpr ⟨all _ pc,D,E,rfl,fun K cl => all _ ((table_closed c d).mp cl)⟩
  refine ⟨H,?_,hr⟩
  constructor
  · intro i j ni nj D E q
    exact (hr _ _).mpr fun K k => k.atoms _ _ ni nj _ _ q
  · intro D E de P Q m n
    exact (hr _ _).mpr fun K k => k.neg _ _ ((hr _ _).mp de _ k) _ _ m n
  · intro D E P Q d₀ p₀ L R m n
    exact (hr _ _).mpr fun K k => k.conj _ _ _ _ ((hr _ _).mp d₀ _ k)
      ((hr _ _).mp p₀ _ k) _ _ m n
  · intro i ni D E de P Q m n
    exact (hr _ _).mpr fun K k => k.some i ni _ _ ((hr _ _).mp de _ k) _ _ m n

end IU13B2.Dyadic.InternalTree.Loom
