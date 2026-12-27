import Stabilizer224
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

def oldOrbit (M : Model.{u}) (J H L y : M.obj) :=
  IU224.orbit M L (induced M J H L) (IU224.restrict M L y)

theorem old_valid (sub : M.sub L J) (dy : IU224.Maps M J (IU224.degrees M) y) :
    M.mem (oldOrbit M J H L y) (orbits M L (induced M J H L)) :=
  (IU224.orbits_mem _ _ _).mpr ⟨_,IU224.rest_maps sub dy,rfl⟩

theorem old_eq (act : Action M J H) (sub : M.sub L J)
    (dw : IU224.Maps M J (IU224.degrees M) w) :
    oldOrbit M J H L y = oldOrbit M J H L w ↔
      ∃ h, M.mem h H ∧ Pointwise M (diff M J L) h ∧
        ∀ j, M.mem j L → read M w (read M h j) = read M y j := by
  rw [oldOrbit,oldOrbit,IU224.orbit_eq (induced_action act sub) (IU224.rest_maps sub dw)]
  constructor
  · rintro ⟨g,hg,l⟩
    obtain ⟨h,hh,k,rfl⟩ := (induced_mem act sub g).mp hg
    refine ⟨h,hh,k,fun j hj => ?_⟩
    have t := l j hj
    rwa [rest_read _ hj,rest_read _ hj,rest_read _ (fixed_moves act sub hh k hj)] at t
  rintro ⟨h,hh,k,l⟩
  refine ⟨_,(induced_mem act sub _).mpr ⟨h,hh,k,rfl⟩,fun j hj => ?_⟩
  rw [rest_read _ hj,rest_read _ hj,rest_read _ (fixed_moves act sub hh k hj),l _ hj]

theorem old_compact (act : Action M J H) (co : CompactOn M J H)
    (sub : M.sub L J) (dw : IU224.Maps M J (IU224.degrees M) w)
    (local₀ : ∀ F, Head M L F → ∃ h, M.mem h H ∧ Pointwise M (diff M J L) h ∧
      ∀ j, M.mem j F → read M w (read M h j) = read M y j) :
    oldOrbit M J H L y = oldOrbit M J H L w := by
  let tag := fun z j => if M.mem j L then M.ordered M.empty (read M z j) else M.ordered M.omega j
  have dv (z) : V (base M) (tag z) := by unfold tag; fu
  let v := fun z => array M J (tag z)
  have rd (z j) (u : M.mem j J) : read M (v z) j = tag z j := array_read (array_spec (dv z)) u
  have cmp : IU224.same M J H (v y) (v w) := by
    apply compact_align co
    intro F hF
    obtain ⟨B,u⟩ := sep F (p:=fun i => M.mem i L) (by fo)
    obtain ⟨h,hh,k,l⟩ := local₀ B ⟨fun _ a => ((u _).mp a).2,fin_sub hF.2 (fun _ a => ((u _).mp a).1)⟩
    refine ⟨h,hh,fun j hj => ?_⟩
    have j₀ := hF.1 _ hj
    rw [rd _ _ ((act.maps _ hh).1 _ j₀),rd _ _ j₀]
    unfold tag
    by_cases a : M.mem j L
    · rw [ite_eq_left a,ite_eq_left (fixed_moves act sub hh k a),l _ ((u _).mpr ⟨hj,a⟩)]
    rw [k _ ((diff_spec _ _ _ _).mpr ⟨j₀,a⟩),ite_eq_right a,ite_eq_right a]
  obtain ⟨h,hh,e⟩ := cmp
  have eq (j) (hj : M.mem j J) : tag w (read M h j) = tag y j := by
    rw [← rd _ _ hj,← rd _ _ ((act.maps _ hh).1 _ hj),e _ hj]
  have k : Pointwise M (diff M J L) h := by
    intro j hj
    obtain ⟨s,n⟩ := (diff_spec _ _ _ _).mp hj
    have u := eq j s
    unfold tag at u
    rw [ite_eq_right n] at u
    split at u
    · exact (M.empty_spec _ (((op_inj (M:=M) u).1.symm) ▸ (0 : N M).ok)).elim
    exact (op_inj (M:=M) u).2
  refine (old_eq act sub dw).mpr ⟨h,hh,k,fun j hj => ?_⟩
  have u := eq j (sub _ hj)
  unfold tag at u
  rw [ite_eq_left hj,ite_eq_left (fixed_moves act sub hh k hj)] at u
  exact (op_inj (M:=M) u).2

end Joined224
