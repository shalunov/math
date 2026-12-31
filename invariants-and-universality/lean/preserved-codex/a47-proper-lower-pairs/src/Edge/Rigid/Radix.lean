import Edge.Rigid.Inherit
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted LeastPredecessor.Internal
noncomputable section
namespace Edge.Rigid
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w q r x y z : N M} {a b c f o : Fn M}
variable {p p' : Γ → N M}
open Classical Computes
open FirstJump.Minima.Internal IU8114.Finite
open Directed.Product Directed.Product.Letter Directed.Product.PrimeRow
set_option maxHeartbeats 75000
set_option maxRecDepth 3000
open scoped FirstJump.Transfer.Internal MartinLR.Grid
open MartinLR.Grid FirstJump.Internal.Estimates
open FirstJump.Transfer.Internal (plus_eq)
variable {op D₀ : N M → N M → N M}
variable {F G H J : N M → N M → N M}
open Directed.Tensor
variable {T : N M → N M → N M} {u v : Fn M} {B R Z : Real M}
variable {P Q : N M}

variable {g : Arithmetic M}

theorem unique_mul (p : 0 < n) (h : n*x = n*y) : x = y :=
  anti (cancel_factor p (.inl h)) (cancel_factor p (.inl h.symm))

theorem reassoc (n d x i t : N M) :
    Letter.pack d (Letter.pack n x i) t = Letter.pack (n*d) x (Letter.pack d i t) := by
  simp only [Letter.pack,mul_eq,plus_eq]
  grind only

theorem suffix_count (g : Arithmetic M) (l : k ≤ m) :
    ∃ d, 0 < d ∧ volume g m = volume g k*d := by
  obtain ⟨r,rfl⟩ := apart l
  apply D.ind (r:=fun r => ∃ d, 0 < d ∧ volume g (plus k r) = volume g k*d) _ _ _ r
  · let i := Num.norm (V.root M)
    let d := Num.norm (V.last (base M))
    exact D.exN (((Num.const _).lt d).and
      ((volumeD g ((Num.const k).add i.up)).eq (timesD (Num.const _) d)))
  · exact ⟨1,next _,by rw [p0,←mul_eq,times_one]⟩
  rintro i ⟨d,h,u⟩
  refine ⟨times d (g.size (plus k i)),tll h (Directed.Product.grow (g.pos _) _),?_⟩
  rw [ps,volume_step,u,←mul_eq,←mul_eq,Grid.chain]

theorem slice_rank (a : Inside f) (p : Range g f) (l : k ≤ m)
    (w : volume g m = volume g k*d) :
    ∃ r, r < d ∧ numeral g f m = Letter.pack d (numeral g f k) r := by
  obtain ⟨r,rfl⟩ := apart l
  apply D.ind (r:=fun i => ∀ d, volume g (plus k i) = volume g k*d →
    ∃ r, r < d ∧ numeral g f (plus k i) = Letter.pack d (numeral g f k) r) _ _ _ r d w
  · let i := (Num.const k).add (Num.norm (V.root M))
    let d := Num.norm (V.last (base M))
    let r := Num.norm (V.last (base M).up)
    apply D.allN
    apply D.imp ((volumeD g i.up).eq (timesD (Num.const _) d))
    exact D.exN ((r.lt d.up).and ((numeralD g (FnV.fixed a) i.up.up).eq
      ((timesD (Num.const _) d.up).add r)))
  · intro b e
    rw [p0] at e ⊢
    have v : b = 1 := unique_mul (volume_pos g k) (e.symm.trans (times_one _).symm)
    exact ⟨0,by rw [v];exact next _,by rw [v,Letter.pack,p0,times_one]⟩
  intro i ih b e
  rw [ps,volume_step] at e
  obtain ⟨d',_,j⟩ := suffix_count g (leP k i)
  obtain ⟨r',t,s⟩ := ih _ j
  have v : b = d'*g.size (plus k i) := by
    apply unique_mul (volume_pos g k)
    rw [←e,j,mul_eq];grind only
  refine ⟨Letter.pack (g.size (plus k i)) r' (f (plus k i)),v.symm ▸ packed t (p _),?_⟩
  rw [ps,numeral_step g a,s,v,←reassoc]
  rfl

end Edge.Rigid
