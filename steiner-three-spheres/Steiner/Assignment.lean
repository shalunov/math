module
public import Steiner.Physical

@[expose] public section

open scoped RealInnerProductSpace
open Set
noncomputable section
namespace Steiner

open scoped Classical

namespace Frame
variable (T : Frame) {i j k : I} {x y z : ℝ}

def handled (a b c : Ball) : Prop := ∃ p : T.Key, (T.assign p).1 = {a,b,c}

lemma handled12 {a b c : Ball} (h : T.handled b a c) : T.handled a b c := by
  unfold handled
  rw [Finset.insert_comm]
  exact h

lemma handled23 {a b c : Ball} (h : T.handled a c b) : T.handled a b c := by
  unfold handled
  rw [Finset.pair_comm b c]
  exact h

lemma handle_raw (hx : UnitOpen x) (hy : UnitOpen y) (hz : UnitOpen z)
    (h : Eligible T.strictBall (T.corner i x) (T.corner j y) (T.corner k z))
    (hc : canon (i,j,k) (x,y,z)) :
    T.handled (T.corner i x) (T.corner j y) (T.corner k z) :=
  T.assign_of_valid (p := (i,j,k)) (u := (x,y,z)) ⟨hc,T.eligible_good hx hy hz h⟩

lemma handle_twice' (hx : UnitOpen x) (hy : UnitOpen y) (hz : UnitOpen z) (hxy : x < y)
    (h : Eligible T.strictBall (T.corner i x) (T.corner i y) (T.corner k z)) :
    T.handled (T.corner i x) (T.corner i y) (T.corner k z) := by
  by_cases g : i ≠ k
  · exact T.handle_raw hx hy hz h (Or.inr ⟨⟨rfl,g⟩,hxy⟩)
  have e := not_ne_iff.mp g
  subst k
  exfalso
  have h0 := T.eligible_good hx hy hz h
  unfold distinct at h0
  rw [T.c_diag] at h0
  rcases lt_trichotomy z x with e | e | e
  · have h1 := T.eligible_good hz hx hy h.swap23.swap12
    unfold distinct at h1
    rw [T.c_diag] at h1
    exact no_three_same (T.A_gt i) e hxy h1
  · subst z
    exact contacts_ne (T.strict_pos _ h.1) h.2.2.2.2.1 rfl
  have eq := (same_contact (T.A_gt i) hx hy hxy).mp h0.2.2.2.1
  have eq' := (same_contact (T.A_gt i) hx hz e).mp h0.2.2.2.2.1
  have e' : y=z := by linarith only [eq,eq']
  subst z
  exact contacts_ne (T.strict_pos _ h.2.1) h.2.2.2.2.2 rfl

lemma handle_twice (hx : UnitOpen x) (hy : UnitOpen y) (hz : UnitOpen z)
    (h : Eligible T.strictBall (T.corner i x) (T.corner i y) (T.corner k z)) :
    T.handled (T.corner i x) (T.corner i y) (T.corner k z) := by
  rcases lt_trichotomy x y with e | e | e
  · exact T.handle_twice' hx hy hz e h
  · subst y; exact (contacts_ne (T.strict_pos _ h.1) h.2.2.2.1 rfl).elim
  exact T.handled12 (T.handle_twice' hy hx hz e h.swap12)

lemma handle_up (ij : i < j) (hx : UnitOpen x) (hy : UnitOpen y) (hz : UnitOpen z)
    (h : Eligible T.strictBall (T.corner i x) (T.corner j y) (T.corner k z)) :
    T.handled (T.corner i x) (T.corner j y) (T.corner k z) := by
  rcases lt_trichotomy j k with jk | jk | jk
  · exact T.handle_raw hx hy hz h (Or.inl ⟨ij,jk⟩)
  · subst k
    exact T.handled12 (T.handled23 (T.handle_twice hy hz hx h.swap12.swap23))
  rcases lt_trichotomy i k with ik | ik | ik
  · exact T.handled23 (T.handle_raw hx hz hy h.swap23 (Or.inl ⟨ik,jk⟩))
  · subst k; exact T.handled23 (T.handle_twice hx hz hy h.swap23)
  exact T.handled23 (T.handled12 (T.handle_raw hz hx hy h.swap23.swap12 (Or.inl ⟨ik,ij⟩)))

theorem assign_surjective : Function.Surjective T.assign := by
  rintro ⟨S,hS⟩
  obtain ⟨a,b,c,h,rfl⟩ := trio_elim hS
  obtain ⟨i,x,hx,rfl⟩ := T.strict_rep h.1
  obtain ⟨j,y,hy,rfl⟩ := T.strict_rep h.2.1
  obtain ⟨k,z,hz,rfl⟩ := T.strict_rep h.2.2.1
  have hh : T.handled (T.corner i x) (T.corner j y) (T.corner k z) := by
    rcases lt_trichotomy i j with e | e | e
    · exact T.handle_up e hx hy hz h
    · subst j; exact T.handle_twice hx hy hz h
    exact T.handled12 (T.handle_up e hy hx hz h.swap12)
  obtain ⟨p,hp⟩ := hh
  exact ⟨p,Subtype.ext hp⟩

theorem key_label {i j k l m n : I} (h : Sorted (i,j,k) ∨ Doubled (i,j,k))
    (g : Sorted (l,m,n) ∨ Doubled (l,m,n))
    (e : (i=l ∧ j=m ∧ k=n) ∨ (i=l ∧ j=n ∧ k=m) ∨ (i=m ∧ j=l ∧ k=n) ∨
      (i=m ∧ j=n ∧ k=l) ∨ (i=n ∧ j=l ∧ k=m) ∨ (i=n ∧ j=m ∧ k=l)) :
    (i,j,k) = (l,m,n) := by
  rcases e with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;>
    simp only [Sorted,Doubled] at h g <;>
    revert h g <;> revert i j k <;> decide


theorem place_unique {p q : Index} {u v : XYZ} (hp : T.valid p u) (hq : T.valid q v)
    (e : T.place p u = T.place q v) : p = q := by
  rcases p with ⟨i,j,k⟩
  rcases q with ⟨l,m,n⟩
  rcases u with ⟨x,y,z⟩
  rcases v with ⟨X,Y,Z⟩
  have t := T.good_eligible hp.2
  have ab := contacts_ne (T.strict_pos _ t.1) t.2.2.2.1
  have ac := contacts_ne (T.strict_pos _ t.1) t.2.2.2.2.1
  have bc := contacts_ne (T.strict_pos _ t.2.1) t.2.2.2.2.2
  apply key_label (hp.1.imp_right And.left) (hq.1.imp_right And.left)
  obtain ⟨hx,hy,hz,_⟩ := hp.2
  obtain ⟨hX,hY,hZ,_⟩ := hq.2
  rcases permute_set e ab ac bc with ⟨h1,h2,h3⟩|⟨h1,h2,h3⟩|⟨h1,h2,h3⟩|⟨h1,h2,h3⟩|⟨h1,h2,h3⟩|⟨h1,h2,h3⟩
  · exact Or.inl (⟨(T.corner_unique hx hX h1).1,
      (T.corner_unique hy hY h2).1,
      (T.corner_unique hz hZ h3).1⟩)
  · exact Or.inr (Or.inl (⟨(T.corner_unique hx hX h1).1,
      (T.corner_unique hy hZ h2).1,
      (T.corner_unique hz hY h3).1⟩))
  · exact Or.inr (Or.inr (Or.inl (⟨(T.corner_unique hx hY h1).1,
      (T.corner_unique hy hX h2).1,
      (T.corner_unique hz hZ h3).1⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (⟨(T.corner_unique hx hY h1).1,
      (T.corner_unique hy hZ h2).1,
      (T.corner_unique hz hX h3).1⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨(T.corner_unique hx hZ h1).1,
      (T.corner_unique hy hX h2).1,
      (T.corner_unique hz hY h3).1⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨(T.corner_unique hx hZ h1).1,
      (T.corner_unique hy hY h2).1,
      (T.corner_unique hz hX h3).1⟩)))))

theorem assign_injective : Function.Injective T.assign := by
  intro p q e
  exact Subtype.ext (T.place_unique (T.choice_spec p) (T.choice_spec q) (congrArg Subtype.val e))

def strict_equiv : T.Key ≃ T.Strict :=
  Equiv.ofBijective T.assign ⟨T.assign_injective,T.assign_surjective⟩

theorem strict_count : Nat.card T.Strict + 2*T.h = 4 := by
  rw [← Nat.card_congr T.strict_equiv]
  exact T.key_count

end Frame
end Steiner
