import S223List
open IU16410 IU823FO IU821FO IU222FO IU221FO Classical
noncomputable section
namespace IU223FO.Lists
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 4500000
set_option maxRecDepth 6500
variable {Γ : Type u} {A : Ctx M Γ}
variable {I J F G i j k a Y W H r d U E K t v z e B : M.obj} {n m w b : N M}

def First (M : Model.{u}) (I B r : M.obj) (w : Real M) :=
  Complete w (read M B r) ∧ ∀ y, Item w 0 y → Miss M I B r y.v

theorem firstD {r : Γ → M.obj} {w : Γ → Real M} (I B : M.obj) (p : V A r) (u : RV A w) :
    D A (fun t => First M I B (r t) (w t)) := by
  apply D.and (completeD u ((V.const B).rd p))
  apply D.allR
  apply D.imp _ (missD I B p.up (RV.view (V.last _)).v)
  unfold Item
  jl
  exact u.up.up.up

def Marked (M : Model.{u}) (I e B : M.obj) (W C : Real M) :=
  ∀ x, ¬ OpenAt W 0 x → ∃ w, First M I B (sample I e x) w ∧
    ∀ i, bit w i = 1 ↔ OpenAt C i x

theorem marked_piece (ad : AD M) (num : Numbered M I e) (l : RealList M I B)
    (bad : ¬Captured M I B) : ∃ W C b, Large W b ∧ Marked M I e B W C := by
  let P := fun x => Bad M I B (sample I e x)
  have d : Region M P := fun h => badD _ _ (sampleD h _ _)
  have pos : ¬Dyadic.Vanishes P := by
    intro u
    apply bad
    apply Null.subset ((Dyadic.sample_null ad num (P:=Bad M I B) d).mpr u)
    intro r _ t
    apply byContradiction
    intro ne
    exact t (fun y hy => byContradiction (fun q => ne ⟨y,hy,q⟩))
  obtain ⟨U,b,k,u⟩ := Dyadic.inner ad d pos
  let T := fun z => ∃ x w : Real M, z = M.ordered x.v w.v ∧
    (P x → First M I B (sample I e x) w)
  have t : D (base M) T := by
    apply D.exR; apply D.exR
    let x := RV.view (V.last (base M))
    let w := RV.view (V.last (base M).up)
    exact ((V.root M).up.up.eq (x.up.v.ord w.v)).and
      ((d x.up).imp (firstD I B (sampleD x.up _ _) w))
  obtain ⟨R,v⟩ := sep (M.power (M.power (M.power M.omega))) t
  have eq (x w : Real M) : Rel R x w ↔ (P x → First M I B (sample I e x) w) := by
    rw [Rel,v]
    constructor
    · rintro ⟨_,a,y,g,h⟩
      obtain ⟨f,j⟩ := op_inj (M:=M) g
      rwa [Real.ext f,Real.ext j]
    exact fun r => ⟨pair_bound ((M.power_spec _ _).mpr x.sub)
      ((M.power_spec _ _).mpr w.sub),x,w,rfl,r⟩
  have tot : Total M R := by
    intro x
    by_cases h : P x
    · obtain ⟨w,p⟩ := list_total l (sample_rows _ _ _) h
      exact ⟨w,(eq _ _).mpr (fun _ => p)⟩
    exact ⟨x,(eq _ _).mpr (fun j => (h j).elim)⟩
  obtain ⟨W,g,⟨C,a⟩,r⟩ := positive_piece ad tot k
  refine ⟨W,C,_,g,fun x h => ?_⟩
  obtain ⟨w,s,y⟩ := a x h
  exact ⟨w,(eq _ _).mp s (u _ (r x h)),y⟩

end IU223FO.Lists
