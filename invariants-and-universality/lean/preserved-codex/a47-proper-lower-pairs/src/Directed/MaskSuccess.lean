import Directed.MaskDecoder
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


namespace MaskRead
open RR.Internal.Consumer RR.Internal.Listing.Path
variable {D : Real M → Prop} {F : Real M → Real M}
variable {L : Engine M} {r : Op M}
set_option maxHeartbeats 1800000

variable {R₀ : Real M → Real M → Prop} {p₀ : Op M}

/-- Single-child instructions. Only good-to-good edges are required.
Each child may have its own label, independently of the other side. -/
structure LocalTable (D : Real M → Prop) (R₀ : Real M → Real M → Prop)
    (m : N M) (r : Op M) : Prop where
  domain : Region M D
  records : BiRegion M R₀
  width : 0 < m
  sparse : Few D (west M).act m
  first : ∀ x, D x → ∀ R, R₀ x R → bit R 0 = bit x (cp 0 0)
  next : ∀ x, D x → ∀ R, R₀ x R → ∀ s, s < eight m → D ((west M).act s x) →
    ∃ T, R₀ ((west M).act s x) T ∧ applyAt r s (Listing.graph R) = Listing.graph T

def inputPair (X Y : Real M) := join (Listing.graph X) (Listing.graph Y)

def Correct (D : Real M → Prop) (R₀ : Real M → Real M → Prop)
    (B : Real M) (p₀ : Op M) (n : N M) :=
  ∀ x y, D x → D y → ∀ R T, R₀ x R → R₀ y T → ∀ t e, ray B x y t e →
    ∀ k, bit (applyAt p₀ n (inputPair R T)) k = 1 ↔ bit B (plus t n) = k

theorem correctD (d : Region M D) (g : BiRegion M R₀) (B : Real M) (p₀ : Op M) :
    LocalPred M (Correct D R₀ B p₀) := by
  intro Γ A i a
  apply IU823FO.D.allR
  apply IU823FO.D.allR
  let x := (RV.view (V.last A)).up
  let y := RV.view (V.last A.up)
  apply IU823FO.D.imp (d x)
  apply IU823FO.D.imp (d y)
  apply IU823FO.D.allR
  apply IU823FO.D.allR
  let R := (RV.view (V.last A.up.up)).up
  let T := RV.view (V.last A.up.up.up)
  apply IU823FO.D.imp (g x.up.up R)
  apply IU823FO.D.imp (g y.up.up T)
  apply IU823FO.D.allN
  apply IU823FO.D.allN
  let t := (Num.norm (V.last A.up.up.up.up)).up
  let e := Num.norm (V.last A.up.up.up.up.up)
  apply IU823FO.D.imp (rayD (RV.const B) x.up.up.up.up y.up.up.up.up t e)
  apply IU823FO.D.allN
  let k := Num.norm (V.last A.up.up.up.up.up.up)
  let P := applyD p₀ a.up.up.up.up ((Listing.graphD R).join (Listing.graphD T))
  exact ((bitD P.up.up.up k).eq (Num.const 1)).iff
    ((bitD (RV.const B) (t.add a.up.up.up.up.up.up).up).eq k)

theorem LocalTable.correct (h : LocalTable D R₀ m r) (j : Solves m r p₀)
    (B : Real M) (n : N M) : Correct D R₀ B p₀ n := by
  apply IU823FO.D.ind (r:=Correct D R₀ B p₀)
    (correctD h.domain h.records _ _ (Num.norm (V.root M))) _ _ n
  · intro x y a b R T c d t e v k
    rw [j.1,inputPair,zero_exact,h.first _ a _ c,h.first _ b _ d,ray_root v,p0]
  intro n ih x y a b R T c d t e v k
  rw [j.2,ps,←sp]
  apply reliable (e:=e) h.width h.domain h.sparse a b
  · intro Γ A i l
    let P := RV.const (A:=A) (inputPair R T)
    let w := (applyD r l (fstD P)).join (applyD r l (sndD P))
    exact (bitD (applyD p₀ (Num.const _) w) (Num.const k)).eq (Num.const _)
  intro s u l o z
  obtain ⟨R',p,q⟩ := h.next _ a _ c s u o
  obtain ⟨T',p',q'⟩ := h.next _ b _ d s u z
  rw [childPair,inputPair,fst_join,snd_join,q,q']
  exact ih _ _ o z R' T' p p' _ _ (ray_child v l) k

end MaskRead

end Directed
