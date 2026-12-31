import Directed.UniformLetters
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

open IU8114.Finite RR.Internal.Representation
variable {p₁ q₁ l₁ : Fn M} {e₁ e₂ e₃ : N M}

variable {I : Type u} {t₀ : I → Real M} {u₁ v₁ w₁ z₁ : I → Fn M}
variable {Y₀ X₀ : I → Real M}

variable {P₁ Q₁ : I → N M → Prop}

namespace SI

theorem toExpansion (g : Arithmetic M) (h : SI t₀ (fun x => bit (X₀ x)))
    (r : ∀ x, ∃ P, MartinLof P (X₀ x)) :
    SI t₀ (fun x => expand g (X₀ x)) := by
  let E := fun x i z => Determines (X₀ x) (volume g i) (lo z) (lo (hi z)) (hi (hi z))
  have d : SI t₀ (fun _ i => volume g (lo i)) := stable (fun _ => volumePC g ident.left)
  have c : SC t₀ (fun x i => E x (lo i) (hi i)) :=
    ((idn.right.left.shift idn.right.right.left).lt
      ((h.ranks idn.right.right.left).mul d)).both
      ((((h.ranks idn.right.right.right).succ).mul d).lt
      (idn.right.left.succ.shift idn.right.right.right))
  have w (x : I) (i : N M) : ∃ z, E x i z := by
    obtain ⟨P,s⟩ := r x
    obtain ⟨j,k,u⟩ := determines_exists s (volume_pos g i)
    exact ⟨cp (part (X₀ x) (volume g i)) (cp j k),by simpa only [E,lo_cp,hi_cp] using u⟩
  obtain ⟨f,u,b⟩ := c.select (E:=E) w
  have v : SI t₀ (fun x i => part (X₀ x) (volume g i)) :=
    u.left.congr (fun x i => (determines_eq (volume_pos g i) (b x i)).symm)
  exact (v.ap idn.succ).cut (v.mul (stable g.sizePC))

theorem fromExpansion (g : Arithmetic M) (r : ∀ x, NonDyadic (X₀ x))
    (u : SI t₀ (fun x => expand g (X₀ x))) : SI t₀ (fun x => bit (X₀ x)) := by
  let E := fun x => Unpack g (expand g (X₀ x))
  let j := idn (t₀:=t₀) |>.left
  let k := idn (t₀:=t₀) |>.right
  have p : SI t₀ (fun _ i => place 0 (lo i)) := (num 0).pair j.succ
  have c : SI t₀ (fun _ i => volume g (place 0 (lo i))) :=
    (stable (f:=volume g) (fun _ => volumePC g ident)).ap p
  have b : SI t₀ (fun x i => numeral g (expand g (X₀ x)) (place 0 (lo i))) :=
    loop (g:=fun x _ i y => plus (times y (g.size i)) (expand g (X₀ x) i)) p (num 0)
      ((idn.right.right.mul ((stable g.sizePC).ap idn.right.left)).add (u.ap idn.right.left))
  have q : SC t₀ (fun x i => E x (lo i) (hi i)) :=
    (c.eq (k.right.shift j)).both (((k.left.mul k.right).le b).both
      (b.lt (k.left.succ.mul k.right)))
  have w (x : I) (m : N M) : ∃ z, E x m z := by
    obtain ⟨t,h⟩ := at_place g m
    refine ⟨cp (rank (X₀ x) m) t,(unpack_iff g (r x) _ _).mpr ?_⟩
    rw [lo_cp,hi_cp]
    exact ⟨h,rfl⟩
  obtain ⟨f,v,a⟩ := q.select (E:=E) w
  have z : SI t₀ (fun x => rank (X₀ x)) :=
    v.left.congr (fun x m => ((unpack_iff g (r x) _ _).mp (a x m)).2)
  exact (z.ap idn.succ).phaseAt.congr (fun x => rank_bit (X₀ x))

end SI

theorem fixed_conversion (g : Arithmetic M) : ∃ bits unroll, ∀ P X, MartinLof P X →
    Implements X bits (bit (name g.project (expand g X))) ∧
    Implements (name g.project (expand g X)) unroll (bit X) := by
  let Ω := {X : Real M // ∃ P, MartinLof P X}
  let x := fun v : Ω => v.val
  let y := fun v : Ω => name g.project (expand g (x v))
  have h := (SI.input x).toExpansion g (fun v => v.property)
  obtain ⟨bits,d⟩ := (h.toName g.projectPC).2
  have u : SI y (fun v => expand g (x v)) :=
    SI.fromName g.projectPC (fun _ => expand_inside g _) (SI.input y)
  have a (v : Ω) : NonDyadic (x v) := by
    obtain ⟨p,r⟩ := v.property
    exact random_nondyadic r
  obtain ⟨unroll,b⟩ := (SI.fromExpansion g a u).2
  exact ⟨bits,unroll,fun p X s => ⟨d ⟨X,p,s⟩,b ⟨X,p,s⟩⟩⟩

end Product

end Directed
