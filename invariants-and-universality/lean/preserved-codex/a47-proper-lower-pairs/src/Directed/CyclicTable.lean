import Directed.AlphabetSize
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted Inverse
noncomputable section
namespace Directed
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w : N M} {a b c f o : Fn M}
variable {B C X Y Z R P Q T U V W G : Real M}
variable {x y z : Γ → Real M} {p q : Γ → N M}
variable {J : Real M → M.obj} {H : M.obj}
open Classical Computes
set_option maxHeartbeats 550000
set_option maxRecDepth 2000


namespace Product
variable {π u v x₀ y₀ r₀ : Fn M} {r : N M}
set_option maxHeartbeats 1400000

namespace Letter
open PrimeRow
variable {u₀ p₀ q₀ h₀ a₀ b₀ c₀ d₀ : N M}

structure Latin (n : N M) (op : N M → N M → N M) : Prop where
  closed : ∀ {x y}, x < n → y < n → op x y < n
  cancel : ∀ {x y x' y'}, x < n → y < n → x' < n → y' < n →
    (x = x' ∨ y = y') → op x y = op x' y' → x = x' ∧ y = y'

def cyc (n x y : N M) :=
  if plus x y < n then plus x y else IU823FO.cut (plus x y) n

theorem cycPC (h : Computes o a) (u : Computes o b) (v : Computes o c) :
    Computes o (fun i => cyc (a i) (b i) (c i)) :=
  (Check.lt (u.add v) h).choose (u.add v) ((u.add v).cut h)

theorem cyc_spec (p : i < n) (q : j < n) :
    cyc n i j < n ∧ (plus i j = cyc n i j ∨ plus i j = plus (cyc n i j) n) := by
  rcases split_lt (plus i j) n with h|h
  · rw [cyc,ite_eq_left h]
    exact ⟨h,.inl rfl⟩
  obtain ⟨u,b⟩ := apart h
  have c := tll (strictR i q) (monoL n (.inr p))
  rw [b] at c
  rw [cyc,ite_eq_right (nlt h),b,cut_plus,comm u n]
  exact ⟨(split_lt _ _).resolve_right fun a => nlt (monoR _ a) c,.inr rfl⟩

theorem cyc_cancel (p : i < n) (q : j < n) (u : k < n)
    (h : cyc n i j = cyc n i k) : j = k := by
  have a := (cyc_spec p q).2
  rw [h] at a
  rcases a with a|a <;> rcases (cyc_spec p u).2 with b|b
  · exact cancel (a.trans b.symm)
  · rw [←a,add_assoc] at b
    exact (nlt (leQ j n) (by rw [←cancel b];exact u)).elim
  · rw [←b,add_assoc] at a
    exact (nlt (leQ k n) (by rw [←cancel a];exact q)).elim
  exact cancel (a.trans b.symm)

theorem cyc_latin (n : N M) : Latin n (cyc n) := by
  refine ⟨fun a b => (cyc_spec a b).1,?_⟩
  rintro i j k l a b c d (rfl|rfl) h
  · exact ⟨rfl,cyc_cancel a b d h⟩
  unfold cyc at h
  rw [comm i j,comm k j] at h
  exact ⟨cyc_cancel b a c h,rfl⟩

def crossOp (n s : N M) (op : N M → N M → N M) (x y : N M) :=
  pack s (cyc n (block s x) (block s y)) (op (offset s x) (offset s y))

theorem cross_latin (n : N M) {op : N M → N M → N M} (v : 0 < s) (a : Latin s op) :
    Latin (times n s) (crossOp n s op) := by
  let b := cyc_latin n
  constructor
  · intro i j p q
    obtain ⟨c,d⟩ := unpack_bound v p
    obtain ⟨e,f⟩ := unpack_bound v q
    exact packed (b.closed c e) (a.closed d f)
  intro i j k l p q u y h z
  obtain ⟨c,d⟩ := unpack_bound v p
  obtain ⟨e,f⟩ := unpack_bound v q
  obtain ⟨c',d'⟩ := unpack_bound v u
  obtain ⟨e',f'⟩ := unpack_bound v y
  obtain ⟨t,w⟩ := pack_inj (a.closed d f) (a.closed d' f') z
  have g := b.cancel c e c' e' (h.imp (congrArg (block s)) (congrArg (block s))) t
  have r := a.cancel d f d' f' (h.imp (congrArg (offset s)) (congrArg (offset s))) w
  have id (m : N M) : pack s (block s m) (offset s m) = m := (split_spec v m).2
  exact ⟨(id i).symm.trans (by rw [g.1,r.1,id]),(id j).symm.trans (by rw [g.2,r.2,id])⟩

end Letter

end Product

end Directed
