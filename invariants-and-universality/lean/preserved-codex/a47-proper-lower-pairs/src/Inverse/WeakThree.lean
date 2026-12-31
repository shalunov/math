import Inverse.Thicken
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

variable {D₀ : N M → Real M} {h : Fn M} {J L : Real M → M.obj} {H : M.obj}

theorem thin_cap (z : Thin (OpenAt U 0) k) : Cap U k 1 :=
  fun n => clopen_price (stageR U 0 n) (stageL U 0 n) (z.sub fun _ => stage_open _)

/-- An effective Π₃ row is an intersection over j of unions over m of
complements of open sets, computed uniformly with the original oracle.
A single oracle jump gives a table of open outer approximations. -/
theorem outer_rows (ad : AD M) (u : Computes (bit X) h) (d : Table D₀ h)
    (v : ∀ i k, Thin (piRow D₀ i) k) :
    ∃ V t, Computes (bit (jump X)) t ∧ Table V t ∧ cheapRows V ∧
      ∀ Z, passesRows V Z → ∀ i, ¬ piRow D₀ i Z := by
  obtain ⟨a,p,b⟩ := selectPrecision u d
  obtain ⟨V,t,r,g,e⟩ := realize (thickenPC u d p) (thickenShort _ _) (thickenInc _ _)
  refine ⟨V,t,r,g,?_,?_⟩
  · intro i k
    obtain ⟨n,l⟩ := thick_cheap ad u d p.1 b (v i) k
    exact ⟨n,thin_cap (l.sub fun x => (e _ x).mp)⟩
  intro Z q i w
  obtain ⟨n,l⟩ := q i
  exact l ((e _ _).mpr (thick_contains u d p.1 w n))

def weakUpper (J : Real M → M.obj) (P Y : Real M) :=
  ∀ D₀ h, Computes (bit Y) h → Table D₀ h → (∀ i k, Thin (piRow D₀ i) k) →
    ∃ Z, J Y = degree (join P Z) ∧ ∀ i, ¬piRow D₀ i Z

theorem avoids.weak (a : avoids J P Y) (ad : AD M) : weakUpper J P Y := by
  intro D₀ h u d v
  obtain ⟨V,t,p,s,c,l⟩ := outer_rows ad u d v
  obtain ⟨Z,e,w⟩ := a V t p s c
  exact ⟨Z,e,l _ w⟩

theorem weak_upper_cone (ad : AD M) (f : MapsDegrees M H) (v : doubleBound L)
    (h : translated (pull M H) P) :
    OnCone (weakUpper (composed M H L) P) := by
  obtain ⟨b,u⟩ := actual_transfer ad f v h
  exact ⟨b,fun x l => (u x l).weak ad⟩

def sigmaFour (Y : Real M) (F : Real M → Prop) :=
  ∃ D₀ h, Computes (bit Y) h ∧ Table D₀ h ∧ ∀ Z, F Z ↔ ∃ i, piRow D₀ i Z

/-- A degree predicate of the actual upper cannot fall in an exceptional
Σ₄ section at a high vertex. The argument transfers via a fresh
representative of the same label, not by evaluating AE at an actual root. -/
theorem avoid_bad_upper (q : weakUpper J P Y) (l : TLe P Y)
    (r : J Y = degree (join P R)) {E : M.obj → Prop}
    (d : sigmaFour Y (fun z => E (degree (join Y z))))
    (g : AE (fun z => ¬ E (degree (join Y z)))) :
    ¬ E (degree (join Y R)) := by
  obtain ⟨D₀,h,u,v,w⟩ := d
  have c (i k) : Thin (piRow D₀ i) k :=
    (g k).sub fun z t n => n ((w _).mpr ⟨i,t⟩)
  obtain ⟨Z,e,a⟩ := q _ _ u v c
  obtain ⟨b,s⟩ := (degree_eq _ _).mp (e.symm.trans r)
  have t : degree (join Y Z) = degree (join Y R) :=
    (degree_eq _ _).mpr ⟨join_le (join_l _ _)
      (((join_r _ _).trans b).trans (join_le (l.trans (join_l _ _)) (join_r _ _))),
      join_le (join_l _ _)
      (((join_r _ _).trans s).trans (join_le (l.trans (join_l _ _)) (join_r _ _)))⟩
  rw [←t]
  intro b
  obtain ⟨i,v⟩ := (w _).mp b
  exact a i v

end Inverse
