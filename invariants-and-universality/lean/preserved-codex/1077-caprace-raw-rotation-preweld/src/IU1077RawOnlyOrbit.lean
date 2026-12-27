import IU1077RawOnlySigma
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace IU1077.Cap.Development.Incidence.Sewing.Pattern
variable {G : Type} [Group G] {f : E →* G} {x : Node f} {r : List (Dart f)}
variable {P : PreDiagram f x r} (D : Pattern P)
noncomputable section

/-- One actual rho step factors through the crossed pair and a
literal same-block successor. No identification of starts is used. -/
theorem rawOnly_rho (a : D.Address) :
    Relation.EqvGen D.RawOnly (D.normalBefore (D.site a))
      (D.normalBefore (D.site (D.rho a))) := by
  rw [D.rho_apply,← D.pre_sigma]
  exact (D.rawOnly_pair a).1

theorem rawOnly_power (a : D.Address) (m : ℕ) :
    Relation.EqvGen D.RawOnly (D.normalBefore (D.site a))
      (D.normalBefore (D.site ((D.rho ^ m) a))) := by
  induction m with
  | zero => exact .refl _
  | succ m ih =>
    rw [pow_succ',Equiv.Perm.mul_apply]
    exact .trans _ _ _ ih (D.rawOnly_rho _)

theorem rawOnly_cycle {a b : D.Address} (h : D.rho.SameCycle a b) :
    Relation.EqvGen D.RawOnly (D.normalBefore (D.site a)) (D.normalBefore (D.site b)) := by
  obtain ⟨m,rfl⟩ := h.exists_nat_pow_eq
  exact D.rawOnly_power a m

def preOrbit : D.RhoOrbit → D.PreWeld :=
  Quotient.lift (fun a => D.preClass (D.normalBefore (D.site a)))
    (fun _ _ h => Quot.eqvGen_sound (D.rawOnly_cycle h))

theorem preOrbit_read (a : D.Address) :
    D.preOrbit (D.orbit a) = D.preClass (D.normalBefore (D.site a)) ∧
    D.preOrbit (D.orbit (D.pair a)) = D.preClass (D.normalAfter (D.site a)) ∧
    D.preOrbit (D.orbit (D.sigma a)) = D.preClass (D.normalAfter (D.site a)) := by
  refine ⟨rfl,?_,?_⟩
  · exact (Quot.eqvGen_sound (D.rawOnly_pair a).2).symm
  rw [D.pre_sigma]
  rfl

theorem preOrbit_rim (u : D.Face) (i : Fin 3) :
    D.preOrbit (D.orbit (D.onRim u i)) = D.preClass (D.faceTag u (D.localRim u i)) := by
  rw [(D.preOrbit_read _).1,onRim,site,← D.local_rim_pos,(D.normal_face u _).1]

theorem preOrbit_exterior (k : Fin D.perimeter.length) :
    D.preOrbit (D.orbit (.inr k)) = D.preClass (D.exteriorTag k.rev) := by
  rw [(D.preOrbit_read _).1,(D.normal_border k).1]

end
end IU1077.Cap.Development.Incidence.Sewing.Pattern
