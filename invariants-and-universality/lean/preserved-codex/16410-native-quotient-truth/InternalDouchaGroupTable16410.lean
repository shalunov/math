import InternalDouchaCuts16410

/-! Internally recognizing the real group part of a labeled diagram. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 9000000

namespace IU16410.DouchaRoster
open ZFCModel
variable {M : ZFCModel.{0}}

def AssocTable (M : ZFCModel.{0}) (A m : M.obj) : Prop :=
  ∀ x y z u v s t, M.mem x A → M.mem y A → M.mem z A →
    MulValues M m x y u → MulValues M m y z v →
    MulValues M m u z s → MulValues M m x v t → s = t

def UnitTable (M : ZFCModel.{0}) (A m e : M.obj) : Prop :=
  ∀ x, M.mem x A → MulValues M m e x x ∧ MulValues M m x e x

def InverseTable (M : ZFCModel.{0}) (A m e i : M.obj) : Prop :=
  ∀ x y, M.mem x A → M.atPair i x y → MulValues M m x y e ∧ MulValues M m y x e

def GroupTable (M : ZFCModel.{0}) (A m e i : M.obj) : Prop :=
  M.mem e A ∧ (∃ P, M.Product A A P ∧ M.Map m P A) ∧
    M.Map i A A ∧ AssocTable M A m ∧ UnitTable M A m e ∧ InverseTable M A m e i

private theorem dAssocTable (M : ZFCModel.{0}) (A m : Nat) :
    M.D (fun s => AssocTable M (s A) (s m)) := by
  unfold AssocTable
  repeat first | apply dMulValues | apply D.equal | apply D.atom | apply D.every | apply D.imp

private theorem dUnitTable (M : ZFCModel.{0}) (A m e : Nat) :
    M.D (fun s => UnitTable M (s A) (s m) (s e)) := by
  unfold UnitTable
  repeat first | apply dMulValues | apply D.atom | apply D.every | apply D.imp | apply D.both

private theorem dInverseTable (M : ZFCModel.{0}) (A m e i : Nat) :
    M.D (fun s => InverseTable M (s A) (s m) (s e) (s i)) := by
  unfold InverseTable
  repeat first | apply dMulValues | apply D.atom | apply D.atPair | apply D.every | apply D.imp | apply D.both

theorem dGroupTable (M : ZFCModel.{0}) (A m e i : Nat) :
    M.D (fun s => GroupTable M (s A) (s m) (s e) (s i)) := by
  unfold GroupTable
  exact (D.atom M e A).both ((D.some ((D.product M (A+1) (A+1) 0).both
    (D.graph M (m+1) 0 (A+1)))).both ((D.graph M i A A).both
      ((dAssocTable M A m).both ((dUnitTable M A m e).both (dInverseTable M A m e i)))))

theorem group_table_of (G : GroupCode M) : GroupTable M G.carrier G.mul G.id G.inv := by
  refine ⟨G.unit_mem,G.binary,G.unary,?_,?_,?_⟩
  · intro x y z u v s t hx hy hz hxy hyz huz hxv
    have a := (mul_values_iff G hx hy).mp hxy
    have b := (mul_values_iff G hy hz).mp hyz
    subst u v
    have c := (mul_values_iff G (SINMetric.product_mem G hx hy) hz).mp huz
    have d := (mul_values_iff G hx (SINMetric.product_mem G hy hz)).mp hxv
    exact c.symm.trans ((G.assoc _ _ _ hx hy hz).trans d)
  · intro x hx
    exact ⟨(mul_values_iff G G.unit_mem hx).mpr (G.unit_law _ hx).1,
      (mul_values_iff G hx G.unit_mem).mpr (G.unit_law _ hx).2⟩
  · intro x y hx ev
    have eq : G.inverse x = y := map_at G.unary ev
    subst y
    exact ⟨(mul_values_iff G hx (SINMetric.inverse_mem G hx)).mpr (G.inv_law _ hx).2,
      (mul_values_iff G (SINMetric.inverse_mem G hx) hx).mpr (G.inv_law _ hx).1⟩

/-- Decoding assumes just the naked membership-language table. It
constructs all the original group laws, not a separate guessed group. -/
theorem group_code_of {A m e i : M.obj} (raw : GroupTable M A m e i) :
    ∃ G : GroupCode M, G.carrier = A ∧ G.mul = m ∧ G.id = e ∧ G.inv = i := by
  obtain ⟨eu,⟨P,p,mp⟩,iv,assoc,unit,inv⟩ := raw
  let mul a b := M.productAt m a b
  have mMap (a b) (ha : M.mem a A) (hb : M.mem b A) :
      M.mem (mul a b) A ∧ MulValues M m a b (mul a b) := by
    have r := mp.2 _ ((p _).mpr ⟨a,b,ha,hb,rfl⟩)
    exact ⟨r.1,_,rfl,r.2⟩
  have mUnique {a b z : M.obj} (h : MulValues M m a b z) : mul a b = z := by
    obtain ⟨_,rfl,ev⟩ := h
    exact map_at mp ev
  let G : GroupCode M := ⟨A,m,e,i,eu,⟨P,p,mp⟩,iv,by
    intro x y z hx hy hz
    have a := mMap x y hx hy
    have b := mMap y z hy hz
    exact assoc _ _ _ _ _ _ _ hx hy hz a.2 b.2 (mMap _ _ a.1 hz).2 (mMap _ _ hx b.1).2,
    by intro x hx; exact ⟨mUnique (unit x hx).1,mUnique (unit x hx).2⟩,
    by
      intro x hx
      have r := inv x _ hx (iv.2 _ hx).2
      exact ⟨mUnique r.2,mUnique r.1⟩⟩
  exact ⟨G,rfl,rfl,rfl,rfl⟩

end IU16410.DouchaRoster

#print axioms IU16410.DouchaRoster.dGroupTable
#print axioms IU16410.DouchaRoster.group_table_of
#print axioms IU16410.DouchaRoster.group_code_of
