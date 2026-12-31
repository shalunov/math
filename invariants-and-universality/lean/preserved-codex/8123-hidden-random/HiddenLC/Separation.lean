import HiddenLC.Model
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
noncomputable section
namespace HiddenLC.Internal
open CohenWords.Internal
universe u
open Classical Computes RR.Internal.Listing
variable {M : Model.{u}} {Γ : Type u} {C : Ctx M Γ}
variable {A B G R Z X Y U W H : Real M} {i j k e w : N M}
variable {a b c d : Fn M} {p q s : Op M} {P Q : N M → Real M → Prop}
set_option maxHeartbeats 2600000
set_option maxRecDepth 4700

variable {a₀ x₀ y₀ z₀ u₀ v₀ : M.obj} {F H₀ K L : Γ → M.obj}
variable {T U₀ : M.obj} {n m : N M} {I J : Γ → N M}
open Listing.Path (atTime timeD)
open FirstJump.Prescribed.Internal (OneGeneric)
open Representation (indexed)
open Reading Listing.Lottery Listing.Lottery.Shift
variable {P₁ Q₁ : Real M → Prop} {x y : Γ → Real M} {K₀ : Γ → N M}
variable {L₀ : Series M} {u' v z t h l r : N M}

variable {d₀ : Op M} {r₀ g₀ : Γ → Real M}

def Excluded (A : Real M) (p q d : Op M) (j w : N M) (P : Real M) :=
  Wide p (join A P) w ∧ ∃ R, ∀ G, InCyl G w → ¬HitTarget A (join A P) R d q j G

theorem targetD (A : Real M) (d q : Op M) (j : N M)
    (b : RV C x) (r : RV C r₀) (g : RV C g₀) :
    D C (fun z => HitTarget A (x z) (r₀ z) d q j (g₀ z)) := by
  apply D.exN; apply D.exN
  let u := (Num.norm (V.last C)).up
  let z := Num.norm (V.last C.up)
  have c := (commitsPC A d (kon j) ident.left ident.right).localPred (u.cp z)
  simp only [lo_cp,hi_cp] at c
  exact c.and (hitsD q (Listing.graphD (b.join g).up.up)
    ((((Num.const j).cp z.lo).cp u).cp (cylD r.up.up ((Num.const (S j)).add u.s))))

theorem excluded_set (A : Real M) (p q d : Op M) (j w : N M) :
    ∃ E : M.obj, M.sub E (M.power M.omega) ∧
      ∀ P : Real M, M.mem P.v E ↔ Excluded A p q d j w P := by
  have defn : Region M (Excluded A p q d j w) := by
    intro Γ C X x
    let b := (RV.const A).join x
    apply D.and (wideD p b (Num.const _))
    apply D.exR;apply allR
    let g := RV.view (V.last C.up)
    let r := (RV.view (V.last C)).up
    exact (inCylD g (Num.const _)).imp (targetD A d q j b.up.up r g).neg
  obtain ⟨E,h⟩ := sep (M.power M.omega) (defn (RV.view (V.root M)))
  refine ⟨E,fun z t => ((h z).mp t).1,fun P => ?_⟩
  rw [h,view_eq,and_iff_right ((M.power_spec _ _).mpr P.sub)]

theorem excluded_null (ad : AD M) (l : FinitePaint p q)
    (c : ∀ i B, Hits s (graph B) i ↔ Covers q i B)
    (b : bit W 0 = 1) (r : SearchSpec A W 1 s d₀) (j w k : N M) :
    Thin (Excluded A p q d₀ j w) k := by
  apply (no_miss ad l c b r j w k).sub
  rintro P ⟨h,R,y⟩ no
  apply no
  refine ⟨h,fun u z e t a => ?_⟩
  have v := (c _ _).mp a
  simp only [Covers,lo_cp,hi_cp,e] at v
  obtain ⟨G,m,g⟩ := v (Cyl R (width j u)) ⟨_,rfl⟩
  exact y G m ⟨u,z,t,g⟩


end HiddenLC.Internal
