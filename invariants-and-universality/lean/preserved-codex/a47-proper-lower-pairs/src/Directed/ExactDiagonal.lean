import Directed.ExactVisits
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

namespace Resolution
open Design Product
variable {F : Obs M} {μ : Real M → Real M → Real M} {w₀ : Fn M}
  {I D₀ : M.obj} {O : Real M} {d : Design M}
set_option maxHeartbeats 1900000
set_option maxRecDepth 4100

theorem goodUpperD (g : DegreeMap J) (q : Coded F) (s : Sampler μ) (w : Inside w₀)
    (P B Q : Real M) : Precision (goodUpper J F μ w₀ P B Q) := by
  intro Γ A j r o l a b
  let d := design M
  apply D.exR
  apply D.exN
  apply D.ex
  apply D.ex
  apply D.exR
  let t := (RV.view (V.last A)).up.up.up.up
  let k := (Num.norm (V.last A.up)).up.up.up
  let u := (V.last A.up.up).up.up
  let m := (V.last A.up.up.up).up
  let z := RV.view (V.last A.up.up.up.up)
  let v := a.up.up.up.up.up
  apply (poolD g q s w P B l.up.up.up.up.up v t k u).and
  apply ((V.degree (t.join (Program.readoutD z (Num.const d.bits)))).eq (V.degree b.up.up.up.up.up)).and
  apply D.allN
  let i := Num.norm (V.last A.up.up.up.up.up)
  let base := entryD u.up i
  exact (i.lt k.up).imp ((d.visitD g q Q base (entryD m.up i) v.up z.up).and
    (clearD P base v.up z.up))

theorem exact_diagonal (ad : AD M) (g : DegreeMap J) (h : High J P C)
    (p : TLe C B) (q : Coded F) (f : ∀ x y, degree x = degree y → Same (F x) (F y))
    (s : Sampler μ) (w : Inside w₀)
    (low : ∀ X, TLe B X → ∃ U V, lowerPlan J Q X U V)
    (st : ∀ X, TLe B X → StableLabel J X ∧ StableAt F X)
    (u : Available J F μ w₀ P B) :
    ∃ k, AE (fun R => MartinLof P R ∧ ∀ O, TLe (join k (join P R)) O →
      ∀ j, 0 < j → goodUpper J F μ w₀ P B Q j R O) := by
  let d := design M
  have b (j) (v : 0 < j) :
      AE (fun R => ∀ b, ∃ T, TLe b T ∧ goodUpper J F μ w₀ P B Q j R T) := by
    apply ((random_ae P).both (u j v)).mono
    rintro R ⟨r,z⟩ b
    obtain ⟨T,e,n,I,y⟩ := z b
    have a := y.2.2.1
    obtain ⟨D₀,l⟩ := plans (I:=I) (n:=n) ad (fun i j => low _ (a i j).1)
    obtain ⟨Z,o⟩ := (common_draw ad g h q f l (fun i j => st _ (a i j).1) r
      (fun i j => ⟨p.trans (a i j).1,r,(a i j).2.1⟩)).exists_mem
    exact ⟨join T (Program.readout Z d.bits),e.trans (join_l _ _),T,n,I,D₀,Z,y,rfl,o⟩
  have t (j) : degreeClosed (goodUpper J F μ w₀ P B Q j) := by
    rintro _ _ _ y ⟨T,n,I,D₀,Z,c,a,o⟩
    exact ⟨T,n,I,D₀,Z,c,a.trans y,o⟩
  obtain ⟨k,z⟩ := uniform_precision ad (goodUpperD g q s w P B Q) t b P
  exact ⟨k,(random_ae P).both z⟩

end Resolution

end Directed
