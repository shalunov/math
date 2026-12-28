import CyclicRoots1636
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
  {X Y Z A B C D S T R k K o p q r a b f i j x y t : V.obj}
namespace Interval
open IU1634.Native.Palette (pair_of)
open Face (Within)
variable {U W F L M H I J E w z n m d e : V.obj}
namespace Cyclic
open IU16410 (Sets GroupCode Point DG)
open scoped Classical
open Exponents
variable {G H : GroupCode V} {𝒳 : Type} {𝒞 : V.Ctx 𝒳}
variable {a' b' c' x' y' z' : Point G} {i' j' k' l' : V.N}
variable {B' C' K' : Point G → Prop} {T' : Circle V}

def Pure (B K : Point G → Prop) :=
  ∀ x : Point G, ∀ n : V.N, B x → K (power x n) → ∃ y, K y ∧ power y n = power x n

def Short (B : Point G → Prop) (d : V.N) :=
  0 < d ∧ ∀ x, B x → power x d = 1

def Separates (B K : Point G → Prop) (x : Point G) (q : Arrow G H) :=
  (∀ y, K y → q.val y = 1) ∧ (∀ i, power (q.val x) i = 1 → power x i = 1) ∧
    ∀ y, B y → ∃ k, q.val y = power (q.val x) k

def Included (B K : Point G → Prop) := ∀ x, B x → K x

theorem split (D : Circle V) (g : Abelian G) (b : Group B') (s : Group K')
    (u : Included K' B') (a : Short B' i') (v : Pure B' K') (h : ¬Included B' K') :
    ∃ x, B' x ∧ ¬ K' x ∧ ∃ q : Arrow G D.G, Separates B' K' x q := by
  have t (x) (e : B' x) : K' (power x i') := by rw [a.2 _ e];exact s.one
  obtain ⟨x,d,c,m,p,w⟩ := max_period b s a.1 t
  have l : (1 : V.N) < d := by
    obtain ⟨y,r,k⟩ : ∃ y, B' y ∧ ¬K' y := by
      by_contra z
      exact h (fun y e => Classical.byContradiction fun j => z ⟨y,e,j⟩)
    obtain ⟨n,f⟩ := s.period y
    exact lt_of_lt_of_le (f.one k (f.bound a.1 (t y r)).1) (w y _ r f)
  obtain ⟨q,k,r⟩ := character g D s m p
  have f := character_image D q b s a.1 t c p w k r
  obtain ⟨y,j,e⟩ := v _ _ c m.1
  let z := x*y⁻¹
  have vq : q.val z = q.val x := by unfold z;rw [q.times,q.inverse,k _ j,inv_one,mul_one]
  have pz : power z d = 1 := by
    unfold z
    rw [prod (g _ _),inv,e,mul_inv_cancel]
  refine ⟨z,b.times c (b.inv (u _ j)),?_,q,k,?_,?_⟩
  · intro j'
    have u' := k _ j'
    rw [vq,r] at u'
    exact one_ne_zero ((D.exact_order _ p).2 _ l (by rw [first,u']))
  · intro i o
    rw [vq,r] at o
    obtain ⟨n,rfl⟩ := (D.exact_order _ p).mult p o
    rw [mul,pz,unit]
  rw [vq]
  exact f

def Combine (K : Point G → Prop) (x y : Point G) := ∃ z, K z ∧ ∃ i : V.N, y = z*power x i

theorem Separates.pure (g : Abelian G) {q : Arrow G H} (b : Group B')
    (c : B' x') (s : Separates B' K' x' q) (e : Pure B' K') :
    Pure B' (Combine K' x') := by
  intro y n a h
  obtain ⟨i,r⟩ := s.2.2 y a
  obtain ⟨z,t,j,f⟩ := h
  let v := power x' i
  have m : power y n = z * power v n := by
    have p := congrArg q.val f
    rw [q.pow,q.times,s.1 _ t,one_mul,q.pow,r,←mul] at p
    have o : power x' (i*n) = power x' j := by
      rcases le_total j (i*n) with r'|r'
      · obtain ⟨d,w⟩ := N.gap r'
        rw [w,Exponents.add] at p ⊢
        rw [s.2.1 _ (mul_left_cancel (p.trans (mul_one _).symm)),mul_one]
      obtain ⟨d,w⟩ := N.gap r'
      rw [w,Exponents.add] at p ⊢
      rw [s.2.1 _ (mul_left_cancel (p.symm.trans (mul_one _).symm)),mul_one]
    unfold v
    rw [←mul,o]
    exact f
  have l : K' (power (y*v⁻¹) n) := by
    rw [prod (g _ _),inv,m,mul_inv_cancel_right]
    exact t
  obtain ⟨z',k',p⟩ := e _ _ (b.times a (b.inv (b.pow c i))) l
  refine ⟨z'*v,⟨z',k',i,rfl⟩,?_⟩
  rw [prod (g _ _),p,prod (g _ _),inv,inv_mul_cancel_right]

end Cyclic
end Interval
end IU1636.Relative
