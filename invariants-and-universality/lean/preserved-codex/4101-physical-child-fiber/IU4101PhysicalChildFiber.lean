import IU4101FinitePermutation
import IU4101LimitActualPath

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101RawPayload
open IU4101FrozenAncestors IU4101LimitLocation IU4102.Native Classical
noncomputable section
namespace IU4101PhysicalChildFiber
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M
set_option maxHeartbeats 85000000
set_option maxRecDepth 19000

def childDigit (p : M.obj) (n k : N M) (i : M.obj) :=
  if i = n.v then k.v else read M p i

def childWord (p : M.obj) (n k : N M) :=
  graphSet (S n).v (childDigit p n k)

theorem child_digit_code {p i : Γ → M.obj} {n k : Γ → N M}
    (dp : V A p) (di : V A i) (dn : Num A n) (dk : Num A k) :
    V A (fun x => childDigit (p x) (n x) (k x) (i x)) :=
  V.ite (di.eq dn.v) dk.v (dp.rd di)

theorem child_word_code {p : Γ → M.obj} {n k : Γ → N M} (dp : V A p) (dn : Num A n) (dk : Num A k) :
    V A (fun x => childWord (p x) (n x) (k x)) :=
  graphSet_code dn.s.v (child_digit_code dp.up (V.last A) dn.up dk.up)

theorem old_word_prefix {p : M.obj} {n : N M} (gp : IU4103.maps p n.v M.omega) (k : N M) :
    IU4103.maps (childWord p n k) (S n).v M.omega ∧
    IU4103.past (childWord p n k) n.v p ∧
    read M (childWord p n k) n.v = k.v := by
  obtain ⟨g,ev⟩ := built_graph (S n).v (P:=IU4102.el M.omega)
    (child_digit_code (V.const p) (V.root M) (Num.const n) (Num.const k)) (fun x hx => by
      unfold childDigit
      by_cases e : x = n.v
      · exact ite_eq_left e ▸ k.ok
      · rw [ite_eq_right e]
        exact (IU4103.typed gp (legal_read_old gp (((original_succ n) x).mp hx |>.resolve_right e))).2)
  have mem : M.mem n.v (S n).v := ((original_succ n) n.v).mpr (.inr rfl)
  have rd : read M (childWord p n k) n.v = k.v :=
    read_old g ((ev _ _).mpr ⟨mem,by simp [childDigit]⟩)
  refine ⟨g,?_,rd⟩
  intro q
  constructor
  · intro pQ
    obtain ⟨x,y,mx,_,pXY⟩ := gp.1 q pQ
    have qeq := (pair_iff _ _ _).mp pXY
    have old : IU4102.val p x y := by
      apply (val_iff _ _ _).mpr
      change M.mem (M.ordered x y) p
      rwa [qeq] at pQ
    have ne : x ≠ n.v := fun e => by
      change M.mem x n.v at mx
      rw [e] at mx
      exact ir n mx
    have hc : IU4102.val (childWord p n k) x y :=
      (ev _ _).mpr ⟨((original_succ n) x).mpr (.inl mx),by rw [childDigit,ite_eq_right ne,read_old gp old]⟩
    refine ⟨?_,x,mx,y,pXY⟩
    rw [qeq]
    exact (val_iff _ _ _).mp hc
  · rintro ⟨cQ,x,mx,y,pXY⟩
    have ne : x ≠ n.v := fun e => by
      change M.mem x n.v at mx
      rw [e] at mx
      exact ir n mx
    have qeq := (pair_iff _ _ _).mp pXY
    have hc : IU4102.val (childWord p n k) x y := by
      apply (val_iff _ _ _).mpr
      change M.mem (M.ordered x y) (childWord p n k)
      rwa [qeq] at cQ
    have old := (ev x y).mp hc
    rw [childDigit,ite_eq_right ne] at old
    rw [qeq,old.2]
    exact (val_iff _ _ _).mp (legal_read_old gp mx)

theorem child_word_recovery (H : IU4102.ZF M.obj) {q p : M.obj} {n : N M}
    (gp : IU4103.maps p n.v M.omega) (gq : IU4103.maps q (S n).v M.omega)
    (hq : IU4103.past q n.v p) :
    q = childWord p n ⟨read M q n.v,
      (IU4103.typed gq (legal_read_old gq (((original_succ n) n.v).mpr (.inr rfl)))).2⟩ := by
  let k : N M := ⟨read M q n.v,
    (IU4103.typed gq (legal_read_old gq (((original_succ n) n.v).mpr (.inr rfl)))).2⟩
  change q = childWord p n k
  obtain ⟨g,past,rd⟩ := old_word_prefix gp k
  apply IU4101TargetRows.old_graph_eq_read H gq g
  intro i hi
  rcases ((original_succ n) i).mp hi with mi|rfl
  · let a := (hq (M.ordered i (read M p i))).mp ((val_iff _ _ _).mp (legal_read_old gp mi))
    let b := (past (M.ordered i (read M p i))).mp ((val_iff _ _ _).mp (legal_read_old gp mi))
    exact (read_old gq ((val_iff _ _ _).mpr a.1)).trans (read_old g ((val_iff _ _ _).mpr b.1)).symm
  · rw [rd]

def slotNumber (W r p : M.obj) (n k : N M) :=
  asN M (read M (wordBank W r) (childWord p n k))

theorem slot_number_code (W : M.obj) {r p : Γ → M.obj} {n k : Γ → N M}
    (dr : V A r) (dp : V A p) (dn : Num A n) (dk : Num A k) :
    Num A (fun x => slotNumber W (r x) (p x) (n x) (k x)) :=
  Num.norm ((word_bank_code W dr).rd (child_word_code dp dn dk))

/-- The consecutive child digits are a bijective indexing of the
actual physical slots with the specified old prefix. This is the
exact rank-word map, with no projection to an abstract copy. -/
theorem actual_child_fiber (H : IU4102.ZF M.obj)
    {a L W u r p : M.obj} (words : PhysicalWordBijections M.omega a L W)
    (ua : M.mem u a) {n : N M} (ur : IU4102.rel L u n.v r)
    (gp : IU4103.maps p n.v M.omega) :
    (∀ i j : N M, slotNumber W r p n i = slotNumber W r p n j → i = j) ∧
    ∀ j : N M,
      (∃ k : N M, slotNumber W r p n k = j) ↔
      ∃ q, IU4103.maps q (S n).v M.omega ∧ IU4103.past q n.v p ∧ IU4102.val (wordBank W r) q j.v := by
  obtain ⟨b,br,gb,on,inj⟩ := words.slots u n.v r (S n).v ua ur (original_succ n)
  have be : wordBank W r = b := word_bank_read words br
  have ch (k : N M) := old_word_prefix gp k
  have out (k : N M) : IU4102.val (wordBank W r) (childWord p n k) (slotNumber W r p n k).v := by
    unfold slotNumber
    rw [be]
    have v := legal_read_old gb (ch k).1
    let j : N M := ⟨read M b (childWord p n k),(IU4103.typed gb v).2⟩
    rw [show asN M (read M b (childWord p n k)) = j from asN_v j]
    exact v
  refine ⟨?_,fun j => ⟨?_,?_⟩⟩
  · intro i j eq
    have x := out i
    have y := out j
    rw [be,eq] at x
    rw [be] at y
    exact N.ext ((ch i).2.2.symm.trans ((congrArg (fun q => read M q n.v) (inj _ _ _ x y)).trans (ch j).2.2))
  · rintro ⟨k,rfl⟩
    exact ⟨_,(ch k).1,(ch k).2.1,out k⟩
  · rintro ⟨q,gq,hq,bq⟩
    obtain ⟨k,qe⟩ : ∃ k : N M, q = childWord p n k := ⟨_,child_word_recovery H gp gq hq⟩
    rw [qe,be] at bq
    have x := out k
    rw [be] at x
    exact ⟨k,N.ext (IU4103.unique gb x bq)⟩

end IU4101PhysicalChildFiber
