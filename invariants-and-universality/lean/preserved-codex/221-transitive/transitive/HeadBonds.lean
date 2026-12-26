import HeadTwoSigns

open IU823
open ZFSet (pair)
open Function
open scoped Classical
noncomputable section
namespace InternalRHead
variable {M : IU823.U} {Z : IU823.TransitiveZF M} {α β γ : Type}
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
open InvariantsUniversality.Chapter8
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.DegreeObstructions (actualDegree ActualDegrees)
open IU1082 (nat)
variable {I : Type} {A : SortM Z I} {T : Box Z α} {x y : α → ℕ}
open Set MeasureTheory
open scoped ENNReal
open InvariantsUniversality.JPCube (fairHaar)
variable {S : Setoid (R M)} {hS : Internal Z S}
open RawBudgetGame (tapePrefix rawCylinder)
open IU821Internal (Basis basicOpen opensCode wordCode openSequence)
open ClassHitTests (rawXor rawXor_add_cancel rawXor_translate_cont)
open IU821Internal (Piece Works onSet omitSet yesSet IFun IPred tiny)
open RawBudgetGame (Word)
open Filter Topology

theorem part_mono {B : Basis} {x : Tape} {k l : ℕ} (h : partOpen B k x) (le : k ≤ l) :
    partOpen B l x := by
  obtain ⟨i,hi,t⟩ := h
  exact ⟨i,hi.trans le,t⟩

namespace Window
variable (W : Window Z)

def reject (n k : ℕ) (x y : Tape) :=
  partOpen W.out k x ∨ partOpen W.out k y ∨
  ∃ j < k,
    (partOpen (W.values (2*Nat.pair 0 j)) k x ∧
     partOpen (W.values (2*Nat.pair n j+1)) k y) ∨
    (partOpen (W.values (2*Nat.pair 0 j+1)) k x ∧
     partOpen (W.values (2*Nat.pair n j)) k y)

def Bond (n : ℕ) (x y : Tape) := ∀ k, ¬ W.reject n k x y

theorem reject_grows {n k l : ℕ} {x y u v : Tape} (h : W.reject n k x y) (le : k ≤ l)
    (a : Agree k x u) (b : Agree k y v) : W.reject n l u v := by
  rcases h with h|h|⟨j,hj,⟨p,q⟩|⟨p,q⟩⟩
  · exact .inl (part_mono (part_move h a) le)
  · exact .inr (.inl (part_mono (part_move h b) le))
  · exact .inr (.inr ⟨j,hj.trans_le le,.inl
      ⟨part_mono (part_move p a) le,part_mono (part_move q b) le⟩⟩)
  · exact .inr (.inr ⟨j,hj.trans_le le,.inr
      ⟨part_mono (part_move p a) le,part_mono (part_move q b) le⟩⟩)

theorem reject_code {r t : α → Tape}
    (hr : V T (fun a => IU1082.real (r a))) (ht : V T (fun a => IU1082.real (t a)))
    (hn : Num T x) (hk : Num T y) :
    D T (fun a => W.reject (x a) (y a) (r a) (t a)) := by
  have p := codePart W.internalOut hr (Num.const 0) hk
  have q := codePart W.internalOut ht (Num.const 0) hk
  have i := Num.last T
  have k := hk.up (N Z)
  have a := (Num.const 2).mul ((Num.const 0).pair i)
  have b := (Num.const 2).mul ((hn.up (N Z)).pair i)
  have u := hr.up (N Z)
  have v := ht.up (N Z)
  have yes := (codePart W.internalBits u a k).and (codePart W.internalBits v b.succ k)
  have no := (codePart W.internalBits u a.succ k).and (codePart W.internalBits v b k)
  exact p.or (q.or (D.some (N Z) ((i.lt k).and (yes.or no))))

theorem bond_inside {n : ℕ} {x y : Tape} (h : W.Bond n x y) :
    x ∉ basicOpen W.out ∧ y ∉ basicOpen W.out := by
  constructor
  · intro hx
    obtain ⟨k,t⟩ := (part_all _ _).mp hx
    exact h k (.inl t)
  · intro hy
    obtain ⟨k,t⟩ := (part_all _ _).mp hy
    exact h k (.inr (.inl t))

def Reads (x : Tape) (u : Listing Z) :=
  ∀ i j, (arr u i j = true ↔ x ∈ basicOpen (W.values (2*Nat.pair i j))) ∧
    (arr u i j = false ↔ x ∈ basicOpen (W.values (2*Nat.pair i j+1)))

theorem bond_iff {n : ℕ} {x y : Tape} {u v : Listing Z}
    (hx : x ∉ basicOpen W.out) (hy : y ∉ basicOpen W.out)
    (hu : W.Reads x u) (hv : W.Reads y v) :
    W.Bond n x y ↔ u 0 = v n := by
  constructor
  · intro h
    apply Subtype.ext
    funext j
    change arr u 0 j = arr v n j
    cases a : arr u 0 j <;> cases b : arr v n j
    · rfl
    · obtain ⟨p,hp⟩ := (part_all _ _).mp ((hu 0 j).2.mp a)
      obtain ⟨q,hq⟩ := (part_all _ _).mp ((hv n j).1.mp b)
      exact (h (p+q+j+1) (.inr (.inr ⟨j,by omega,.inr
        ⟨part_mono hp (by omega),part_mono hq (by omega)⟩⟩))).elim
    · obtain ⟨p,hp⟩ := (part_all _ _).mp ((hu 0 j).1.mp a)
      obtain ⟨q,hq⟩ := (part_all _ _).mp ((hv n j).2.mp b)
      exact (h (p+q+j+1) (.inr (.inr ⟨j,by omega,.inl
        ⟨part_mono hp (by omega),part_mono hq (by omega)⟩⟩))).elim
    · rfl
  · intro eq k t
    have e (j) : arr u 0 j = arr v n j := congrArg (fun x : R M => x.val j) eq
    rcases t with h|h|⟨j,_,⟨p,q⟩|⟨p,q⟩⟩
    · exact hx ((part_all _ _).mpr ⟨_,h⟩)
    · exact hy ((part_all _ _).mpr ⟨_,h⟩)
    · have a := (hu 0 j).1.mpr ((part_all _ _).mpr ⟨_,p⟩)
      have b := (hv n j).2.mpr ((part_all _ _).mpr ⟨_,q⟩)
      rw [e,b] at a
      contradiction
    · have a := (hu 0 j).2.mpr ((part_all _ _).mpr ⟨_,p⟩)
      have b := (hv n j).1.mpr ((part_all _ _).mpr ⟨_,q⟩)
      rw [e,b] at a
      contradiction

end Window

theorem bonded {e : Numbering A} {a : Samples A} {f : Output A hS} {W : Window Z}
    (h : ExactWindow e a f W) (x y : R M) (hx : x.val ∉ basicOpen W.out)
    (hy : y.val ∉ basicOpen W.out) :
    (∃ n, W.Bond n x.val y.val) ↔ f (draw a (splitReal e x)) = f (draw a (splitReal e y)) := by
  obtain ⟨u,hu,ru⟩ := h x hx
  obtain ⟨v,hv,rv⟩ := h y hy
  have t := (cell_iff _).mp ((hu (u 0)).mp ⟨0,rfl⟩)
  constructor
  · rintro ⟨n,hn⟩
    have eq := (W.bond_iff hx hy ru rv).mp hn
    exact t.symm.trans ((cell_iff _).mp ((hv (u 0)).mp ⟨n,eq.symm⟩))
  · intro eq
    obtain ⟨n,hn⟩ := (hv (u 0)).mpr ((cell_iff _).mpr (t.trans eq))
    exact ⟨n,(W.bond_iff hx hy ru rv).mpr hn.symm⟩

end InternalRHead
