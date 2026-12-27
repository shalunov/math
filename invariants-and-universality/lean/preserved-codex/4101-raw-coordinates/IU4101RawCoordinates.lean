import IU4101ChartLift
import IU4102ActualRawBasic
import IU4101Interval
import IU823Codes

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift Classical
noncomputable section
namespace IU4101RawCoordinates
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 2500000
set_option maxRecDepth 6200

local instance instModelMem (M : Model.{u}) : Membership M.obj M.obj := membership M

/-- Use the original pure-membership syntax inside the exact model's
    existing formula-in-context API. -/
theorem of_formula (p : IU4102.F) {s : Nat → Γ → M.obj}
    (ds : ∀ n, V A (s n)) : D A (fun a => IU4102.sat p (fun n => s n a)) := by
  induction p generalizing Γ with
  | mem i j => exact (ds i).mem (ds j)
  | eq i j => exact (ds i).eq (ds j)
  | bot => exact D.no A
  | imp p q hp hq => exact (hp ds).imp (hq ds)
  | all p hp =>
    apply D.all
    let t := fun n (a : Γ × M.obj) => IU4102.push a.2 (fun i => s i a.1) n
    have dt (n : Nat) : V A.up (t n) := by
      cases n with
      | zero => exact V.last A
      | succ n => exact (ds n).up
    exact hp dt

theorem limit_code {x : Γ → M.obj} (dx : V A x) :
    D A (fun a => IU4102.lim (x a)) := by
  apply D.congr (of_formula (IU4103.limF 0) (fun _ => dx))
  exact fun _ => IU4103.limS _ _

theorem zero_code {x : Γ → M.obj} (dx : V A x) :
    D A (fun a => IU4102.void (x a)) := by
  apply D.congr (of_formula (IU4103.voidF 0) (fun _ => dx))
  exact fun _ => IU4103.voidS _ _

def LimitClass (a I : M.obj) (n : N M) :=
  ∃ i, M.mem i a ∧ IU4102.val I i (lo n).v ∧ IU4102.lim i

def BinaryClass (a I : M.obj) (n : N M) :=
  ∃ i, M.mem i a ∧ IU4102.val I i (lo n).v ∧ ¬ IU4102.lim i

private theorem class_code {n : Γ → N M} (dn : Num A n) (a I : M.obj) :
    D A (fun t => BinaryClass a I (n t)) ∧ D A (fun t => LimitClass a I (n t)) := by
  let i := V.last A
  have val : D A.up (fun x => IU4102.val I x.2 (lo (n x.1)).v) :=
    (((i.ord dn.up.lo.v).mem (V.const I))).congr (fun _ => (val_iff _ _ _).symm)
  exact ⟨D.ex ((i.mem (V.const a)).and (val.and (limit_code i).neg)),
    D.ex ((i.mem (V.const a)).and (val.and (limit_code i)))⟩

/-- Actual two kind-specific rank/slot/position index sets, obtained by
    one Separation each from the internal omega, with an unchanged
    original ordinal injection. -/
theorem actual_coordinate_sets (a I : M.obj) :
    ∃ B L : M.obj, M.sub B M.omega ∧ M.sub L M.omega ∧
      ∀ n : N M, (M.mem n.v B ↔ BinaryClass a I n) ∧
        (M.mem n.v L ↔ LimitClass a I n) := by
  let i := Num.norm (V.root M)
  obtain ⟨B,b⟩ := sep M.omega (class_code i a I).1
  obtain ⟨L,l⟩ := sep M.omega (class_code i a I).2
  refine ⟨B,L,fun x hx => ((b x).mp hx).1,fun x hx => ((l x).mp hx).1,fun n => ⟨?_,?_⟩⟩
  · rw [b,asN_v,and_iff_right n.ok]
  · rw [l,asN_v,and_iff_right n.ok]

def coord (i k n : N M) := cp i (cp k n)

theorem coordinate_class_at {a I : M.obj}
    (inj : ∀ x y z, IU4102.val I x z → IU4102.val I y z → x = y)
    {i : M.obj} (hi : M.mem i a) {r k n : N M} (ir : IU4102.val I i r.v) :
    (BinaryClass a I (coord r k n) ↔ ¬ IU4102.lim i) ∧
      (LimitClass a I (coord r k n) ↔ IU4102.lim i) := by
  unfold BinaryClass LimitClass coord
  rw [lo_cp]
  exact ⟨⟨fun ⟨j,_,v,l⟩ => (inj _ _ _ v ir) ▸ l,fun l => ⟨i,hi,ir,l⟩⟩,
    ⟨fun ⟨j,_,v,l⟩ => (inj _ _ _ v ir) ▸ l,fun l => ⟨i,hi,ir,l⟩⟩⟩

theorem coordinate_classes_disjoint {a I : M.obj}
    (inj : ∀ x y z, IU4102.val I x z → IU4102.val I y z → x = y) (n : N M) :
    ¬ (BinaryClass a I n ∧ LimitClass a I n) := by
  rintro ⟨⟨i,_,a,hi⟩,⟨j,_,b,hj⟩⟩
  exact hi ((inj _ _ _ b a) ▸ hj)

/-- At nonzero height there are unboundedly many binary coordinates
    from bottom rank, and the limit class is unbounded precisely when
    an actual nonzero limit occurs below that same height. -/
theorem coordinate_classes_unbounded (HZ : IU4102.ZF M.obj) {a I B L : M.obj}
    (oa : IU4102.ord a) (na : ¬ IU4102.void a)
    (g : IU4102.graph I (IU4102.el a) (IU4102.el M.omega))
    (r : ∀ n : N M, (M.mem n.v B ↔ BinaryClass a I n) ∧ (M.mem n.v L ↔ LimitClass a I n)) :
    (∀ i : N M, ∃ j : N M, i ≤ j ∧ M.mem j.v B) ∧
      ((∀ i : N M, ∃ j : N M, i ≤ j ∧ M.mem j.v L) ↔ ∃ i, M.mem i a ∧ IU4102.lim i) := by
  have build (i : M.obj) (ia : M.mem i a) (n : N M) :
      ∃ k : N M, n ≤ k ∧ (¬ IU4102.lim i → M.mem k.v B) ∧
        (IU4102.lim i → M.mem k.v L) := by
    obtain ⟨z,v⟩ := IU4103.total g ia
    let j : N M := ⟨z,(IU4103.typed g v).2⟩
    let k := coord j 0 n
    refine ⟨k,ll (cpR _ _) (cpR _ _),?_,?_⟩
    · intro l
      exact (r k).1.mpr ⟨i,ia,by simpa [k,coord] using v,l⟩
    · intro l
      exact (r k).2.mpr ⟨i,ia,by simpa [k,coord] using v,l⟩
  have z := IU4101.emptyBelow HZ M.empty_spec oa na
  refine ⟨fun n => ?_,⟨fun u => ?_,?_⟩⟩
  · obtain ⟨k,h,e,_⟩ := build M.empty z n
    exact ⟨k,h,e (fun l => l.1 M.empty_spec)⟩
  · obtain ⟨j,_,h⟩ := u 0
    obtain ⟨i,ia,_,l⟩ := (r j).2.mp h
    exact ⟨i,ia,l⟩
  · rintro ⟨i,ia,l⟩ n
    obtain ⟨j,e,_,h⟩ := build i ia n
    exact ⟨j,e,h l⟩

end IU4101RawCoordinates
