import HeadPairedSteps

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

/-- Fusion yields a model real, not just an external branch through
the dense sets. -/
theorem stretch_limit {s c : HistFn} (hc : Num (N Z) c)
    (h : ∀ n, Stretch s n (c n) (c (n+1))) :
    ∃ x : R M, Regular s x.val ∧ ∀ n, Fits (c n) x.val := by
  obtain ⟨x,hx⟩ := longer_limit hc fun i => (h i).1
  exact ⟨x,fun i => ⟨_,need_shift (h i).2 le_rfl (hx (i+1))⟩,hx⟩

/-- A new row is protected at each stage. The end points may still
differ on a finite, row-dependent set of bits. -/
theorem tied_limit {s : HistFn} {c : HistFn} (eq : ∀ n, width (c n).unpair.1 = width (c n).unpair.2)
    (h : ∀ n, SeparateStep M s n (c n) (c (n+1))) {x y : Tape}
    (hx : ∀ n, Fits (c n).unpair.1 x) (hy : ∀ n, Fits (c n).unpair.2 y)
    (i : ℕ) : {j : ℕ | x (Nat.pair i j) ≠ y (Nat.pair i j)}.Finite := by
  let L := fun n => width (c n).unpair.1
  have grow : StrictMono L := strictMono_nat_of_lt_succ fun n => (h n).1.1.1
  refine (finite_Iio (L (i+1))).subset ?_
  intro j ne
  change j < L (i+1)
  by_contra! ge
  let k := Nat.pair i j
  have hk : L (i+1) ≤ k := ge.trans (Nat.right_le_pair _ _)
  have ex : ∃ n, k < L n := ⟨k+1,grow.id_le _⟩
  let m := Nat.find ex
  have hm : k < L m := Nat.find_spec ex
  have lm : i+1 < m := grow.lt_iff_lt.mp (hk.trans_lt hm)
  obtain ⟨n,hn⟩ : ∃ n, m = n+1 := ⟨m-1,by omega⟩
  have le : L n ≤ k := le_of_not_gt (Nat.find_min ex (show n < m by omega))
  rw [hn] at hm
  have bit := (h n).2.2.2.1 k le hm (by simp only [k,Nat.unpair_pair]; omega)
  have ty : k < width (c (n+1)).unpair.2 := by rw [← eq]; exact hm
  exact ne ((hx (n+1) k hm).trans (bit.trans (hy (n+1) k ty).symm))

theorem separate_impossible {e : Numbering A} {a : Samples A} {f : Output A hS}
    {s : HistFn} (hs : CatStrategy e a f s) :
    ¬ ∀ n i, width (Nat.unpair i).1 = width (Nat.unpair i).2 →
      ∃ j, SeparateStep M s n i j := by
  intro go
  let P := fun i : ℕ => width i.unpair.1 = width i.unpair.2
  obtain ⟨c,hc,eq,h⟩ := branch P (Nat.pair 0 0) (by simp [P]) (SeparateStep M s)
    (codeSeparate Z hs.1) go (fun _ _ _ t => t.2.2.1)
  obtain ⟨x,hx,fx⟩ := stretch_limit hc.left fun n => (h n).1
  obtain ⟨y,hy,fy⟩ := stretch_limit hc.right fun n => (h n).2.1
  have dif := tied_limit eq h fx fy
  have same : draw a (splitReal e x) = draw a (splitReal e y) := by
    apply finite_changes
    intro i
    rw [split_spec,split_spec]
    exact dif (e.num i)
  obtain ⟨n,hn⟩ := record_matches hs (x:=x) (y:=y) hx hy (congrArg f.fn same)
  exact (h n).2.2.2.2 x y (fx (n+1)) (fy (n+1)) hn

/-- A single pair of finite prefixes and a single bound on the
retained rows work for all the indicated internal inputs at once. -/
theorem local_agreement {e : Numbering A} {a : Samples A} {f : Output A hS}
    {s : HistFn} (hs : CatStrategy e a f s) :
    ∃ n i j : ℕ, width i = width j ∧
      ∀ x y : R M, Regular s x.val → Regular s y.val → Fits i x.val → Fits j y.val →
        Tied n (width i) x.val y.val →
        f (draw a (splitReal e x)) = f (draw a (splitReal e y)) := by
  obtain ⟨n,hn⟩ := not_forall.mp (separate_impossible hs)
  obtain ⟨d,hd⟩ := not_forall.mp hn
  obtain ⟨w,bad⟩ := not_imp.mp hd
  refine ⟨n,d.unpair.1,d.unpair.2,w,fun x y hx hy hi hj ht => ?_⟩
  have key : Coincide s n x.val y.val := by
    by_contra ne
    have h := separate_of (x:=x) (y:=y) hx hy hi hj ht ne
    rw [Nat.pair_unpair] at h
    exact bad h
  obtain ⟨u,hu,fu⟩ := read_classes hs (x:=x) hx
  obtain ⟨v,hv,fv⟩ := read_classes hs (x:=y) hy
  have eq : v n = u 0 := Subtype.ext (funext fun j =>
    (congrFun (congrFun hv n) j).trans ((key j).symm.trans (congrFun (congrFun hu 0) j).symm))
  exact ((cell_iff _).mp ((fu (u 0)).mp ⟨0,rfl⟩)).symm.trans
    ((cell_iff _).mp ((fv (u 0)).mp ⟨n,eq⟩))

end InternalRHead
