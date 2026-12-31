import Directed.Forward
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

variable {g : Arithmetic M} {D₀ : Design M}

variable {L : Real M → Fn M} {T₀ : Fn M → Fn M}

variable {h₀ p₀ a₀ b₀ c₀ : N M}

open RR.Internal.Cubical
open FirstJump.Scalar.Internal (NonDyadic random_nondyadic rankPC)

theorem binary_part (r : NonDyadic X) (m : N M) : part X (pow m) = rank X m := by
  have h : ceilingAt X (pow m) (S (rank X m)) := ceiling_interval (m:=m)
    (by rw [power_right];exact refl _)
  apply anti (ltS.mp ((part_lt (pow_pos _) (ltS.mpr (zle _))).mpr h))
  apply (total _ _).resolve_right
  intro q
  have e := strict_lower r (pow_pos m) ((part_lt (pow_pos _) (llt (zle _) q)).mp q) m
  rw [power_right] at e
  exact ir _ e

def accommodates (g : Arithmetic M) (n m : N M) :=
  ∃ t, volume g n = stretch t m

theorem accommodatesD (g : Arithmetic M) (a : Num A p) (b : Num A q) :
    D A (fun z => accommodates g (p z) (q z)) :=
  D.exN ((volumeD g a.up).eq (stretchD (Num.norm (V.last _)) b.up))

theorem accommodates.extend (h : accommodates g n m) (p : n ≤ j) : accommodates g j m := by
  obtain ⟨l,rfl⟩ := apart p
  apply D.ind (r:=fun i => accommodates g (plus n i) m) _ _ _ l
  · exact accommodatesD g ((Num.const n).add (Num.norm (V.root M))) (Num.const _)
  · rw [p0];exact h
  intro i q
  obtain ⟨t,v⟩ := q
  exact ⟨times t (g.size (plus n i)),by rw [ps,volume_step,v,scale_times]⟩

theorem at_place (g : Arithmetic M) (n : N M) : accommodates g (place 0 n) n := by
  apply D.ind (r:=fun i => accommodates g (place 0 i) i) _ _ _ n
  · let z := Num.norm (V.root M)
    exact accommodatesD g ((Num.const _).cp z.s) z
  · exact ⟨_,(stretch_zero _).symm⟩
  intro i h
  have p : place 0 i < place 0 (S i) := cp_lt (strictR _ (next _))
  apply accommodates.extend _ (Sle.mpr p)
  obtain ⟨y,q⟩ := g.even (place 0 i) (by rw [place,hi_cp];exact sn _)
  obtain ⟨t,v⟩ := h
  refine ⟨times t y,?_⟩
  rw [volume_step,v,q,ev,times_add,stretch_s,scale_times]

end Product

end Directed
