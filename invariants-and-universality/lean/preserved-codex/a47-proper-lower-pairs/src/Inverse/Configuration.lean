import Inverse.Decoder
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted
noncomputable section
namespace Inverse
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w : N M} {a b c f o : Fn M}
variable {B C X Y Z R P Q T U V W G : Real M}
variable {x y z : Γ → Real M} {p q : Γ → N M}
open Classical Computes
set_option maxHeartbeats 720000
set_option maxRecDepth 1100

variable {D₀ : M.obj} {s₀ : Γ → M.obj}

theorem glbD (a : RV A x) (b : RV A y) (c : RV A z) :
    D A (fun w => glb (x w) (y w) (z w)) := by
  apply (D.TLe c a).and
  apply (D.TLe c b).and
  apply allR
  let r := RV.view (V.last A)
  exact (D.TLe r a.up).imp ((D.TLe r b.up).imp (D.TLe r c.up))

theorem rowD (a : RV A x) (b : RV A y) (c : RV A z) (s : IU823FO.V A s₀) :
    D A (fun w => Row (x w) (y w) (z w) (s₀ w)) := by
  apply (cutD a b c).and
  apply D.and
  · apply D.allN
    exact cutD a.up b.up (entryD s.up (Num.norm (V.last A)))
  apply D.allN
  apply D.allN
  let i := (Num.norm (V.last A)).up
  let j := Num.norm (V.last A.up)
  let u := entryD s.up.up i
  let v := entryD s.up.up j
  exact (i.eq j).neg.imp (((V.degree (u.join v)).eq (V.degree b.up.up)).and
    (glbD u v c.up.up))

def configuration (Q Y : Real M) := ∃ X D₀, Row Q Y X D₀

theorem configurationD : BiRegion M configuration := by
  intro Γ A x y a b
  apply D.exR
  apply D.ex
  exact rowD a.up.up b.up.up (RV.view (V.last A)).up (V.last _)

theorem KCut.chg (h : KCut Q Y C) (e : degree Y = degree Z) : KCut Q Z C := by
  obtain ⟨u,l,s,b,g,v,t,p,k⟩ := h
  obtain ⟨a,w⟩ := (degree_eq _ _).mp e
  refine ⟨u,l.trans a,fun q => s (a.trans q),b,g,v,t.trans e,p,k.mono ?_⟩
  intro r q x y f d
  have n := join_le (w.trans (join_l Y r)) (join_r _ _)
  exact q x y (f.trans n) (d.trans n)

theorem configuration_closed : degreeClosed (configuration (M:=M)) := by
  rintro q y z e ⟨m,d,u,v,t⟩
  exact ⟨m,d,u.chg e,fun i => (v i).chg e,fun i j p =>
    ⟨(t i j p).1.trans e,(t i j p).2⟩⟩

theorem row_lower (h : Row Q Y X D₀) (p : TLe B Q) : Row B Y X D₀ :=
  ⟨h.1.lower p,fun i => (h.2.1 i).lower p,h.2.2⟩

def family (A₀ T U Y C : Real M) :=
  KCut A₀ Y C ∧ TLe U C ∧ degree (join T C) = degree Y

theorem config_family (p : configuration (join A₀ (join U R)) (join T R)) :
    ∃ X D₀, Row A₀ (join T R) X D₀ ∧ family A₀ T U (join T R) X ∧
      ∀ i, family A₀ T U (join T R) (entry M D₀ i) := by
  obtain ⟨m,d,h⟩ := p
  have k (C) (w : KCut (join A₀ (join U R)) (join T R) C) :
      family A₀ T U (join T R) C := by
    have z := (join_r _ _).trans w.1
    exact ⟨w.lower (join_l _ _),(join_l _ _).trans z,(degree_eq _ _).mpr
      ⟨join_le (join_l _ _) w.2.1,join_le (join_l _ _)
        (((join_r _ _).trans z).trans (join_r _ _))⟩⟩
  exact ⟨m,d,row_lower h (join_l _ _),k _ h.1,fun i => k _ (h.2.1 i)⟩

theorem family_join {A₀ E : Real M} (h : degree (join U V) = degree T)
    (a : family A₀ T U Y C) (b : family A₀ T V Z E) :
    degree (join C E) = degree (join Y Z) := by
  have t : TLe T (join C E) := ((degree_eq _ _).mp h).2.trans
    (join_le (a.2.1.trans (join_l _ _)) (b.2.1.trans (join_r _ _)))
  exact (degree_eq _ _).mpr ⟨join_le (a.1.2.1.trans (join_l _ _)) (b.1.2.1.trans (join_r _ _)),
    join_le (((degree_eq _ _).mp a.2.2).2.trans (join_le t (join_l _ _)))
      (((degree_eq _ _).mp b.2.2).2.trans (join_le t (join_r _ _)))⟩

end Inverse
