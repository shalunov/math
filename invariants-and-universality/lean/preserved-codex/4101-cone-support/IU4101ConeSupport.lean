import IU4101PhysicalConeAction

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology
open IU4101RawPayload IU4101LimitLocation IU4101FrozenAncestors IU4101PhysicalChildFiber
open IU4101SubtreeWordSwap IU4101PhysicalConeAction IU4102.Native Classical
noncomputable section
namespace IU4101ConeSupport
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M
set_option maxHeartbeats 90000000
set_option maxRecDepth 19000

def DescendsThrough (L W u h : M.obj) (n v : N M) (i : M.obj) (k : N M) :=
  ∃ d : N M, IU4102.rel L u d.v i ∧ n ≤ d ∧
    IU4102.val (wordBank W h) (initial (slotWord W i k) (S n)) v.v

theorem fixed_word_if_no_hit (H : IU4102.ZF M.obj) {p : M.obj} {d : N M}
    (gp : IU4103.maps p d.v M.omega) (parent : M.obj) (n x y : N M)
    (away : n < d → initial p n = parent → asN M (read M p n.v) ≠ x ∧ asN M (read M p n.v) ≠ y) :
    swapWord parent p n x y d = p := by
  obtain ⟨q,r⟩ := swap_word_read gp parent n x y
  apply IU4101TargetRows.old_graph_eq_read H q gp
  intro i hi
  let j : N M := ⟨i,IU311Internal.bounded_nat d i hi⟩
  have jd : j < d := hi
  change read M (swapWord parent p n x y d) j.v = read M p j.v
  rw [r j jd,transformed]
  by_cases hit : j.v = n.v ∧ initial p n = parent
  · have e : j = n := N.ext hit.1
    have nd : n < d := e ▸ jd
    have z := away nd hit.2
    rw [ite_eq_left hit,e,flipDigit,ite_eq_right z.1,ite_eq_right z.2]
    let k : N M := ⟨read M p n.v,(IU4103.typed gp (legal_read_old gp nd)).2⟩
    exact congrArg N.v (asN_v k)
  · rw [ite_eq_right hit]

theorem initial_is_child (H : IU4102.ZF M.obj) {p : M.obj} {d n : N M}
    (g : IU4103.maps p (S d).v M.omega) (nd : n ≤ d)
    (parent : M.obj) (name : initial p n = parent) :
    initial p (S n) = childWord parent n (asN M (read M p n.v)) := by
  have sn : S n ≤ S d := monoS nd
  have en : n ≤ S d := ll (le_of_lt (next _)) sn
  have gn := (initial_read g en).1
  have gsn := (initial_read g sn).1
  have part : IU4103.past (initial p (S n)) n.v (initial p n) := by
    have q := initial_past gsn (le_of_lt (next n))
    rwa [nested_initial H g sn (le_of_lt (next n))] at q
  have r := child_word_recovery H gn gsn part
  have e : read M (initial p (S n)) n.v = read M p n.v :=
    (initial_read g sn).2 n (next n)
  have ow : M.mem (read M p n.v) M.omega :=
    (IU4103.typed g (legal_read_old g (tll (next n) sn))).2
  let k : N M := ⟨read M p n.v,ow⟩
  have eqN : (⟨read M (initial p (S n)) n.v,
      (IU4103.typed gsn (legal_read_old gsn (((original_succ n) n.v).mpr (.inr rfl)))).2⟩ : N M) =
        asN M (read M p n.v) := by
    change _ = asN M k.v
    rw [asN_v k]
    exact N.ext e
  rw [eqN,name] at r
  exact r

/-- A genuine physical subtree transposition fixes every vertex that
does not descend through either of the two explicitly exchanged
physical slots. This is the finite-matching preservation guard. -/
theorem fixes_off_cones (H : IU4102.ZF M.obj) {a L W u h : M.obj}
    (trees : AddressTrees M.omega a L W) (ua : M.mem u a)
    {n : N M} (atN : IU4102.rel L u n.v h)
    {parent : M.obj} (g0 : IU4103.maps parent n.v M.omega)
    (x y : N M) (i : M.obj) (k : N M)
    (noX : ¬ DescendsThrough L W u h n (slotNumber W h parent n x) i k)
    (noY : ¬ DescendsThrough L W u h n (slotNumber W h parent n y) i k) :
    slotSwap L W u parent n x y i k = k := by
  by_cases hi : ∃ d : N M, IU4102.rel L u d.v i
  · obtain ⟨d,di⟩ := hi
    obtain ⟨b,ib,gb,_,_⟩ := trees.words.slots u d.v i (S d).v ua di (original_succ d)
    have eq := word_bank_read trees.words ib
    have gp := (slot_word_read trees ua di k).1
    have norm (j : N M) : IU4102.val (wordBank W h) (childWord parent n j)
        (slotNumber W h parent n j).v := by
      obtain ⟨e,he,ge,_,_⟩ := trees.words.slots u n.v h (S n).v ua atN (original_succ n)
      rw [slotNumber,word_bank_read trees.words he]
      have g := legal_read_old ge (old_word_prefix g0 j).1
      let k' : N M := ⟨read M e (childWord parent n j),(IU4103.typed ge g).2⟩
      rw [show asN M k'.v = k' from asN_v k']
      exact g
    have away : n < S d → initial (slotWord W i k) n = parent →
        asN M (read M (slotWord W i k) n.v) ≠ x ∧ asN M (read M (slotWord W i k) n.v) ≠ y := by
      intro lt pa
      have nd : n ≤ d := (ltS.mp lt).elim Or.inl Or.inr
      have hx := initial_is_child H gp nd parent pa
      exact ⟨fun ex => noX ⟨d,di,nd,by rw [hx,ex]; exact norm x⟩,
        fun ey => noY ⟨d,di,nd,by rw [hx,ey]; exact norm y⟩⟩
    have fix := fixed_word_if_no_hit H gp parent n x y away
    have a := slot_swap_word trees ua di parent n x y k
    have b' := (slot_word_read trees ua di k).2
    rw [fix,eq] at a
    rw [eq] at b'
    exact N.ext (IU4103.unique gb a b')
  · rw [slotSwap,ite_eq_right hi]

end IU4101ConeSupport
