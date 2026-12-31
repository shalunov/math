import HiddenLC.Exceptional
import HiddenLC.Target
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

def AllTargets (A : Real M) (e : N M) (P : Real M) :=
  ∀ R G V : Real M, OneGeneric (jump (join A P)) G →
    OneGeneric (join (join A P) R) G → Output e (join (join A P) G) V →
    MartinLof (join A V) R → TLe V (join A P)

theorem allTargetsD (A : Real M) : ChoiceDef M (AllTargets A) := by
  intro Γ C I X i x
  apply allR;apply allR;apply allR
  let r := (RV.view (V.last C)).up.up
  let g := (RV.view (V.last C.up)).up
  let v := RV.view (V.last C.up.up)
  let b := ((RV.const A).join x).up.up.up
  exact (genericD (IU8114.jumpD b) g).imp ((genericD (b.join r) g).imp
    ((outputD i.up.up.up (b.join g) v).imp
      ((mlD ((RV.const A).join v) r).imp (D.TLe v b))))

theorem fixed_program (ad : AD M) (A : Real M) (e : N M) :
    Almost (AllTargets A e) := by
  let W := tape (fun _ : N M => (1:N M))
  have b : bit W 0 = 1 := ((inside_const (1:N M)).bit_tape 0).trans b1
  obtain ⟨p,y⟩ := make_row M
  obtain ⟨q,l⟩ := make_paint (indexed e)
  obtain ⟨s,c⟩ := make_cover q
  obtain ⟨d,m,f,u,a⟩ := committed_search A W 1 s p (y.paid A)
  apply (good_parameters ad l c b f).mono
  intro P h R G V g t v r
  apply byContradiction; intro no
  obtain ⟨j,j₀⟩ := a.avoids r
  obtain ⟨n,n₀⟩ := no_target t (join_l _ _) l.total v y u j₀
  obtain ⟨w,v₀,z,dense⟩ := local_typical (p:=indexed e) (X:=V) g v n
  apply h j w
  have rich : Rich (indexed e) (join A P) w := ⟨⟨G,V,v₀,v,no⟩,dense⟩
  refine ⟨rich.wide,fun i t eq p₁ ok => ?_⟩
  have hit := (c _ _).mp ok
  let word := Cyl R (width j i)
  have req : Level (width j i) word := ⟨R,rfl⟩
  simp only [Covers,lo_cp,hi_cp,eq] at hit
  obtain ⟨H,k,o⟩ := hit word req
  exact n₀ H (z H k) ⟨i,t,p₁,o⟩

/-- All program indices and all three quantified reals belong to M.
The exceptional set in the prior parameter is covered at every internal
precision. AD suffices for the choices made in these estimates. -/
theorem hiddenRandomIndividual (ad : AD M) (A : Real M) :
    Almost (fun P => ∀ R G V : Real M, OneGeneric (jump (join A P)) G →
      OneGeneric (join (join A P) R) G → TLe V (join (join A P) G) →
      MartinLof (join A V) R → TLe V (join A P)) := by
  apply (Almost.countable ad (allTargetsD A) (fixed_program ad A)).mono
  intro P h R G V g t v m
  obtain ⟨e,y⟩ := output_iff.mp v
  exact h e R G V g t y m

theorem hiddenRandomIndividual_ad_dc (ad : AD M) (_dc : DC M) (A : Real M) :
    ∀ k : N M, Thin (fun P => ¬ (∀ R G V : Real M, OneGeneric (jump (join A P)) G →
      OneGeneric (join (join A P) R) G → TLe V (join (join A P) G) →
      MartinLof (join A V) R → TLe V (join A P))) k :=
  hiddenRandomIndividual ad A


end HiddenLC.Internal
