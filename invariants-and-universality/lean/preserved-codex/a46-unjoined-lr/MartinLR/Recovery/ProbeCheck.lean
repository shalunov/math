import MartinLR.Recovery.SignalCheck
open IU16410 IU823FO IU821FO IU8111 IU8114
open FirstJump.Minima.Internal FirstJump.Internal.Shifted
open Classical RR.Internal Computes
noncomputable section
namespace MartinLR.Recovery
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3000000
set_option maxRecDepth 4600
variable {Γ : Type u} {A : Ctx M Γ}
variable {x y z r s t b m c U W : Real M} {i j k n w : N M}
variable {P Q : Real M → Prop} {a d f : Fn M}

namespace Triangle
open RR.Internal.Rounding RR.Internal.Cubical
variable {p q u v h l L R X Y Z B : N M}
local infixl:65 " +ₙ " => plus
local infixl:70 " *ₙ " => times

open RR.Internal.Reading RR.Internal.Listing.Lottery.Shift
variable {X Y Z : N M → Real M} {b₀ c₀ d₀ e₀ t₀ p₀ q₀ o₀ : Fn M}
variable {o : Real M}

theorem failurePC (o : Real M) (e g w i : N M)
    (n : Computes (bit o) f) (k : Computes (bit o) d₀)
    (m : Computes (bit o) b₀) (l : Computes (bit o) c₀) (v : Accessible (bit o) X) :
    Check (bit o) (fun j => Failure o e g (f j) w i (d₀ j) (b₀ j) (c₀ j) (X j)) := by
  let r := access_conditioned v.even (kon w)
  let s := access_conditioned v.odd (kon i)
  have y := r.weave s
  let p := l.look (y.even.even.cylinder m)
  exact ((Check.eq p.left (kon 1)).both ((Check.eq p.right.left k).both
    (signalPC o e g n k y.even y.odd p.right))).neg

theorem highPC (o : Real M) (e g w i : N M)
    (n : Computes (bit o) f) (k : Computes (bit o) d₀)
    (m : Computes (bit o) b₀) (l : Computes (bit o) c₀) :
    Check (bit o) (fun j => High o e g (f j) w i (d₀ j) (b₀ j) (c₀ j)) := by
  let R := fun j => Failure o e g (f j) w i (d₀ j) (b₀ j) (c₀ j)
  let L := fun j => ev (useBits (d₀ j) (b₀ j))
  have u : Computes (bit o) L := (k.add (m.add m)).add (k.add (m.add m))
  have t : Computes (bit o) (fun j => size (R j) (L j)) := by
    apply countLevelPC (T:=fun j => slice (R j) (L j)) _ u (fun _ _ ⟨x,v,_⟩ => ⟨x,v⟩)
    apply ((levelPC (u.ap ident.left) ident.right).both
      (failurePC o e g w i (n.ap ident.left) (k.ap ident.left) (m.ap ident.left)
        (l.ap ident.left) (sampleAccess ident.right))).congr
    exact fun _ => (slice_iff (failureL o e g _ w i _ _ _) _).symm
  exact Check.le (shiftPC t (kon _)) (shiftPC (kon 1) u)

end Triangle
end MartinLR.Recovery
