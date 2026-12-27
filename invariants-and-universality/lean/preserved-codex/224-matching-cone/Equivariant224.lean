import Residual224
open IU16410 IU823FO IU821FO Classical
noncomputable section
namespace Joined224
universe u
set_option maxHeartbeats 4200000
set_option maxRecDepth 6000
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open IU221FO IU222FO IU222FO.Dyadic
variable {I G a e J H b d T U f K L r : M.obj}
variable {E o y F : M.obj}
open IU224 (Action Preserves Layout UF Witness orbits out)
variable {i j t v s w p q h B C : M.obj}

variable {g : M.obj}
theorem moved (act : Action M I G) (ha : IU222FO.Rows M I a)
    (p₀ : Preserves M I G a) (hg : M.mem g G) (hr : IU222FO.Rows M I r) :
    let r' := IU224.along M I g r
    IU222FO.Rows M I r' ∧ out M I G a f t r = out M I G a f t r' ∧
      ∀ i, M.mem i I → degree (X M a r' i) = degree (X M a r (read M g i)) := by
  let r' := IU224.along M I g r
  have hr' := raw.mpr (IU224.along_maps (fun _ h => h) (act.maps _ hg) (raw.mp hr))
  have e : IU224.restrict M I a = a := IU224.map_eq
    (IU224.rest_maps (fun _ h => h) (raw.mp ha)) (raw.mp ha) (fun _ h => rest_read _ h)
  have y := IU224.move_draw act (raw.mp ha) p₀ hg (fun _ h => h) (raw.mp hr)
  rw [e] at y
  have eq : IU224.same M I G (IU224.draw M I a r') (IU224.draw M I a r) :=
    ⟨g,hg,fun i hi => (IU224.along_read _ _ hi).symm.trans (congrArg (fun x => read M x i) y)⟩
  have t₀ := (IU224.orbit_eq act (IU224.draw_maps _ _ (raw.mp ha) (raw.mp hr))).mpr eq
  refine ⟨hr',by rw [out,out,← t₀],fun i hi => ?_⟩
  have b := congrArg (fun x => read M x i) y
  simp only [IU224.along_read _ _ hi,sameDraw ha hr,sameDraw ha hr',
    array_read (drawn _ _ _ _) hi,array_read (drawn _ _ _ _) ((act.maps _ hg).1 _ hi)] at b
  exact b.symm

def Symmetry (M : Model.{u}) (I G J H p : M.obj) :=
  ∀ g, M.mem g G → ∃ h, M.mem h H ∧ Pointwise M (Unmarked M J p) h ∧
    ∀ j, M.mem j J → ∀ i, M.mem i I →
      (M.mem i (read M p j) ↔ M.mem (read M g i) (read M p (read M h j)))

theorem equivariant (m : FairFacts M) (ci : CountableIn M I)
    (ha : IU222FO.Rows M I a) (src : Action M I G) (pres : Preserves M I G a)
    (act : Action M J H) (hf : M.mem f (Witness M I G J H T)) (ht : M.mem t T)
    {O : M.obj}
    (n : Typical M I (Normal M I G a f J b p t O))
    (old : Typical M I (OldAt M I G a f J H p t o)) : Symmetry M I G J H p := by
  intro g hg
  have v := src.maps _ hg
  have inj (i j) (hi : M.mem i I) (hj : M.mem j I) (e : read M g i = read M g j) : i = j := by
    obtain ⟨k,_,z⟩ := src.inv _ hg
    rw [← (z _ hi).2,e,(z _ hj).2]
  obtain ⟨r,hr,⟨nr,y,hy,ay,ey⟩,x,hx,ax,ex⟩ :=
    realize m ci (typical_pair (typical_pair n old) (pullRows old v inj))
  obtain ⟨_,q,e⟩ := moved (f:=f) (t:=t) src ha pres hg hr
  rw [← q] at hx
  have ho := out_valid ha hf ht hr
  obtain ⟨h₀,h₀',z⟩ := orbit_compare act ho hx hy
  let L := Unmarked M J p
  obtain ⟨k,hk,fk,a₀⟩ := (old_eq act (old_sub p) ((IU224.rep_iff act ho _).mp hy).1).mp
    (ex.trans ey.symm)
  obtain ⟨l,hl,w⟩ := act.inv _ hk
  obtain ⟨h,hh,u⟩ := act.mul _ _ h₀' hl
  have agree (j) (hj : M.mem j L) : read M h₀ j = read M k j := by
    have g₀ := old_sub p _ hj
    exact byContradiction fun ne => (((nr.2 _ hy).1.1 _ ((act.maps _ h₀').1 _ g₀)).1 _
      ((act.maps _ hk).1 _ g₀) ne).1 ((z _ g₀).trans (a₀ _ hj).symm)
  have prof (j) (hj : M.mem j J) : read M p (read M l j) = read M p j := by
    by_cases a : M.mem j L
    · have b₀ : Pointwise M (diff M J L) l := by
        intro i hi
        have t' := (w i ((diff_spec _ _ _ _).mp hi).1).2
        rwa [fk _ hi] at t'
      rw [((unmarked_mem _).mp (fixed_moves act (old_sub p) hl b₀ a)).2,((unmarked_mem _).mp a).2]
    have t' := (w j hj).2
    rw [fk j ((diff_spec _ _ _ _).mpr ⟨hj,a⟩)] at t'
    rw [t']
  refine ⟨h,hh,fun j hj => by
    rw [u _ (old_sub p _ hj),agree _ hj,(w _ (old_sub p _ hj)).2],fun j hj i hi => ?_⟩
  rw [u _ hj,prof _ ((act.maps _ h₀').1 _ hj),← ax _ hj,← ay _ ((act.maps _ h₀').1 _ hj),
    mark,mark,z _ hj,support_spec,support_spec,and_iff_right hi,and_iff_right (v.1 _ hi)]
  obtain ⟨a₁,a₂⟩ := (degree_eq _ _).mp (e _ hi)
  exact ⟨fun ⟨d,d',l⟩ => ⟨d,d',a₂.trans l⟩,fun ⟨d,d',l⟩ => ⟨d,d',a₁.trans l⟩⟩

end Joined224
