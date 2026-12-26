import IU845Arith
namespace IU845
universe u
variable {M : Type u} [L.Structure M]
structure Base (M : Type u) [L.Structure M] where
  Z : ZF M
  w : M
  hw : Omega w

@[ext] structure N (b : Base M) where
  val : M
  mem : val ∈ₘ b.w

namespace N
noncomputable section
variable {b : Base M}
instance : Zero (N b) := ⟨⟨b.hw.1.1.choose,b.hw.1.1.choose_spec.2⟩⟩
theorem zero : EmptySet (0 : N b).val := b.hw.1.1.choose_spec.1
def suc (x : N b) : N b :=
  ⟨(b.hw.1.2 _ x.mem).choose,(b.hw.1.2 _ x.mem).choose_spec.2⟩
theorem succ (x : N b) : Succ x.val x.suc.val := (b.hw.1.2 _ x.mem).choose_spec.1
instance : _root_.One (N b) := ⟨suc 0⟩
instance : _root_.Add (N b) :=
  ⟨fun x y => ⟨(b.Z.plus b.hw x.mem _ y.mem).choose,(b.Z.plus b.hw x.mem _ y.mem).choose_spec.1⟩⟩
instance : _root_.Mul (N b) :=
  ⟨fun x y => ⟨(b.Z.times b.hw x.mem _ y.mem).choose,(b.Z.times b.hw x.mem _ y.mem).choose_spec.1⟩⟩
theorem plus (x y : N b) : Add b.w x.val y.val (x+y).val :=
  (b.Z.plus b.hw x.mem _ y.mem).choose_spec
theorem times (x y : N b) : Mul b.w x.val y.val (x*y).val :=
  (b.Z.times b.hw x.mem _ y.mem).choose_spec
theorem az (x : N b) : x + 0 = x :=
  N.ext ((plus x 0).unique b.Z b.hw (b.Z.addEmpty x.mem zero))
theorem ac (x y : N b) : x + y = y + x :=
  N.ext ((plus x y).unique b.Z b.hw (plus y x).comm)
theorem asu (x y : N b) : x + y.suc = (x + y).suc :=
  N.ext ((plus x _).unique b.Z b.hw ((plus x y).up b.Z b.hw y.succ (x+y).succ))
theorem mz (x : N b) : x * 0 = 0 :=
  N.ext ((times x 0).unique b.Z b.hw (b.Z.mulEmpty _ (0 : N b).mem zero))
theorem msu (x y : N b) : x * y.suc = x * y + x :=
  N.ext ((times x _).unique b.Z b.hw ((times x y).up b.Z y.succ (plus _ _)))
theorem sone (x : N b) : x + 1 = x.suc := (asu x 0).trans (congrArg suc (az x))
theorem si {x y : N b} (h : x.suc = y.suc) : x = y :=
  N.ext (b.Z.succInj (show Succ x.val y.suc.val from h ▸ x.succ) y.succ)
theorem ns (x : N b) : x.suc ≠ 0 := fun e =>
  zero (b := b) x.val (e ▸ ((x.succ x.val).mpr (.inr rfl)))
theorem ind (P : N b → Prop) (Q : M → Prop)
    (d : D (fun v : Fin 1 → M => Q (v 0))) (e : ∀ n : N b, Q n.val ↔ P n)
    (z : P 0) (s : ∀ n, P n → P n.suc) : ∀ n, P n := by
  have all : ∀ n, n ∈ₘ b.w → Q n := by
    apply b.Z.omegaInd b.hw Q d
    · exact fun _ h => b.Z.emptyEq zero h ▸ (e 0).mpr z
    · intro n nw ih l t
      let x : N b := ⟨n,nw⟩
      have p := (e x.suc).mpr (s x ((e x).mp ih))
      exact b.Z.succEq x.succ t ▸ p
  exact fun n => (e n).mp (all n.val n.mem)

def Eval (f : N b → N b) := ∃ R : M → M → Prop,
    D (fun v : Fin 2 → M => R (v 0) (v 1)) ∧ ∀ x : N b, ∀ y, R x.val y ↔ (f x).val = y
theorem con (a : N b) : Eval (fun _ => a) :=
  ⟨fun _ y => a.val = y,dEq (atomParam _) (atomVar 1),fun _ _ => Iff.rfl⟩
theorem var : Eval (fun x : N b => x) :=
  ⟨Eq,dEq (atomVar 0) (atomVar 1),fun _ _ => Iff.rfl⟩

theorem Eval.op {f g : N b → N b} (ef : Eval f) (eg : Eval g)
    (op : N b → N b → N b) (T : M → M → M → Prop)
    (dt : D (fun v : Fin 3 → M => T (v 0) (v 1) (v 2)))
    (h : ∀ x y : N b, ∀ t, T x.val y.val t ↔ (op x y).val = t) :
    Eval (fun n => op (f n) (g n)) := by
  obtain ⟨R,d,r⟩ := ef
  obtain ⟨S,j,s⟩ := eg
  refine ⟨fun x y => ∃ i k, R x i ∧ S x k ∧ T i k y,?_,?_⟩
  · apply dEx
    apply dEx
    apply dAnd
    · exact Set.Definable.preimage_comp
        (![Sum.inl (Sum.inl 0),Sum.inl (Sum.inr 0)] : Fin 2 → (Fin 2 ⊕ Fin 1) ⊕ Fin 1) d
    apply dAnd
    · exact Set.Definable.preimage_comp
        (![Sum.inl (Sum.inl 0),Sum.inr 0] : Fin 2 → (Fin 2 ⊕ Fin 1) ⊕ Fin 1) j
    exact Set.Definable.preimage_comp
      (![Sum.inl (Sum.inr 0),Sum.inr 0,Sum.inl (Sum.inl 1)] :
         Fin 3 → (Fin 2 ⊕ Fin 1) ⊕ Fin 1) dt
  · intro x y
    simp only [r,s]
    constructor
    · rintro ⟨i,k,rfl,rfl,t⟩
      exact (h _ _ _).mp t
    · exact fun e => ⟨_,_,rfl,rfl,(h _ _ _).mpr e⟩

theorem Eval.add {f g : N b → N b} (ef : Eval f) (eg : Eval g) :
    Eval (fun n => f n + g n) := by
  apply ef.op eg (· + ·) (Add b.w)
  · exact dAdd (atomParam _) (atomVar 0) (atomVar 1) (atomVar 2)
  · exact fun x y _ => ⟨(plus x y).unique b.Z b.hw,fun e => e ▸ plus x y⟩

theorem Eval.mul {f g : N b → N b} (ef : Eval f) (eg : Eval g) :
    Eval (fun n => f n * g n) := by
  apply ef.op eg (· * ·) (Mul b.w)
  · exact dMul (atomParam _) (atomVar 0) (atomVar 1) (atomVar 2)
  · exact fun x y _ => ⟨(times x y).unique b.Z b.hw,fun e => e ▸ times x y⟩

theorem alg (f g : N b → N b) (ef : Eval f) (eg : Eval g)
    (z : f 0 = g 0) (s : ∀ n, f n = g n → f n.suc = g n.suc) : ∀ n, f n = g n := by
  obtain ⟨R,d,r⟩ := ef
  obtain ⟨S,j,t⟩ := eg
  refine ind (fun n => f n = g n) (fun x => ∃ y, R x y ∧ S x y) ?_ ?_ z s
  · apply dEx
    let a : Fin 2 → Fin 1 ⊕ Fin 1 := ![Sum.inl 0,Sum.inr 0]
    exact dAnd (Set.Definable.preimage_comp a d) (Set.Definable.preimage_comp a j)
  · intro n
    simp only [r,t]
    exact ⟨fun ⟨_,u,v⟩ => N.ext (u.trans v.symm), fun e => ⟨_,rfl,congrArg val e.symm⟩⟩

macro "ieval" : tactic => `(tactic| repeat' first | apply con | exact var | apply Eval.add | apply Eval.mul)
theorem aa (x y : N b) : ∀ z, x + y + z = x + (y + z) := by
  apply alg (fun n => x+y+n) (fun n => x+(y+n))
  · ieval
  · ieval
  · rw [az,az]
  · intro n h
    rw [asu,asu,asu,h]

theorem zm : ∀ x : N b, 0 * x = 0 := by
  apply alg (fun n : N b => 0*n) (fun _ => 0)
  · ieval
  · ieval
  · exact mz _
  · intro n h
    rw [msu,az,h]

theorem sm (x : N b) : ∀ y, x.suc * y = x*y + y := by
  apply alg (fun n => x.suc * n) (fun n => x*n + n)
  · ieval
  · ieval
  · rw [mz,mz,az]
  · intro n h
    rw [msu,msu,h,asu,asu,aa,aa,ac n x]

theorem mc (x : N b) : ∀ y, x*y = y*x := by
  apply alg (fun n => x*n) (fun n => n*x)
  · ieval
  · ieval
  · rw [mz,zm]
  · intro n h
    rw [msu,sm,h]

theorem distrib (x y : N b) : ∀ z, x*(y+z) = x*y + x*z := by
  apply alg (fun n => x*(y+n)) (fun n => x*y + x*n)
  · ieval
  · ieval
  · rw [az,mz,az]
  · intro n h
    rw [asu,msu,msu,h,aa]

theorem ma (x y : N b) : ∀ z, x*y*z = x*(y*z) := by
  apply alg (fun n => x*y*n) (fun n => x*(y*n))
  · ieval
  · ieval
  · rw [mz,mz,mz]
  · intro n h
    rw [msu,msu,h,distrib]

theorem mo (x : N b) : x * 1 = x := by
  change x * suc 0 = _
  rw [msu,mz,ac,az]

instance : CommSemiring (N b) where
  add_assoc := aa
  add_comm := ac
  zero_add := fun x => (ac 0 x).trans (az x)
  add_zero := az
  mul_assoc := ma
  mul_comm := mc
  mul_one := mo
  one_mul := fun x => (mc 1 x).trans (mo x)
  mul_zero := mz
  zero_mul := zm
  left_distrib := distrib
  right_distrib := fun x y z => by rw [mc,distrib,mc z x,mc z y]
  nsmul := nsmulRec
end
end N
end IU845
