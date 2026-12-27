import IU873JointMap
import IU881MartinOuter

/-! InvariantChoice.tex, inv:p:jump. The original observation and the
joint have the same translated law. All assertions use the one given
membership model, including its own omega, lists and programs. -/
open IU16410 IU823FO IU881 IU873
open IU873.Machine (jump)
noncomputable section
universe u

namespace IU873Whole
variable {M : Model.{u}} {I a H : M.obj} {b : Real M}

/-- Apply the checked essential-row projection to this list and this H.
The exclusion is supplied by the actual theorem on the very same M. -/
theorem support_for_image (ad : AD M) (d : lists M I a) (law : ImageLaw I a H b) :
    SupportFacts I a H :=
  IU873Client.needed872_of_no_failureCode M (IU881.Freeze.no_failureCode M)
    ad I a d H b law

/-- The essential inputs have matched parameters. The same joint map
works for all vectors and every internal subset in the image-law test. -/
theorem joint_for_image (ad : AD M) (d : lists M I a) (law : ImageLaw I a H b) :
    Matched (essentials I a H) a b ∧
    ImageLaw I a (jointMap I (essentials I a H) b) b ∧
    ∀ v, M.mem v (vectors M I) → ∀ j : Real M,
      degree j = read M (jointMap I (essentials I a H) b) v ↔
        IsJoint b (essentials I a H) v j := by
  have f := support_for_image ad d law
  have p := parameter_match ad law (support_rows ad f)
  obtain ⟨l⟩ := (listing_iff _).mp (support_size ad law f)
  refine ⟨p,joint_law d l p,fun v hv j => ⟨?_,fun t => (read_joint hv t).symm⟩⟩
  intro eq
  obtain ⟨k,t⟩ := joint_exists l (essentials_sub I a H) (essentials_nat d H) hv b
  have e := (degree_eq j k).mp (eq.trans (read_joint hv t))
  intro z
  exact Iff.trans ⟨fun q => e.2.trans q,fun q => e.1.trans q⟩ (t z)

/-- One full internal set carries the factorization, exact all-row
incidence, both low identities and both inequalities for every choice
of representatives of the two actual degrees. -/
theorem simultaneous_event (ad : AD M) (d : lists M I a) (law : ImageLaw I a H b) :
    FiniteNonempty (M:=M) (essentials I a H) ∧
    ∃ (l : Listing M (essentials I a H)) (K D : M.obj),
      l.Factors I a H K ∧ M.mem D (coins M I a) ∧ M.sub D (fullEvent I a H b) ∧
      Determines I a H D ∧ ∀ v, M.mem v D →
        read M H v = read M K (l.restrictVec v) ∧
        (∀ i : N M, M.mem i.v I → (ComputesRow H i v ↔ M.mem i.v (essentials I a H))) ∧
        (∃ j y : Real M, degree j = read M (jointMap I (essentials I a H) b) v ∧
          degree y = read M H v) ∧
        ∀ j y : Real M, degree j = read M (jointMap I (essentials I a H) b) v →
          degree y = read M H v →
          IsJoint b (essentials I a H) v j ∧ LowOver b j ∧ LowOver b y ∧
          TLe j y ∧ TLe y (jump j) ∧ degree (jump y) = degree (jump j) := by
  obtain ⟨size,l,K,A,f,pa,sub,det,ok⟩ :=
    IU873Client.common_jump_event ad d law (IU881.Freeze.no_failureCode M ad)
  have facts := support_for_image ad d law
  let D := lowPart A (essentials I a H) H b
  have hd : M.mem D (coins M I a) := lowPart_full ad d law facts l pa
  have da : M.sub D A := fun v hv => ((mem_lowPart _ _ _ _ v).mp hv).1
  refine ⟨size,l,K,D,f,hd,fun v hv => sub v (da v hv),
    fun v w hv hw => det v w (da v hv) (da w hw),?_⟩
  intro v hv
  have u := da v hv
  have vec := ((event_mem I a H b v).mp (sub v u)).1
  have readback := (joint_for_image ad d law).2.2 v vec
  obtain ⟨factor,rows,⟨r,s,t,q⟩,bounds⟩ := ok v u
  refine ⟨factor,rows,⟨r,s,(readback r).mpr t,q⟩,?_⟩
  intro j y jv yv
  have joint := (readback j).mp jv
  have low := low_readback hv joint yv
  exact ⟨joint,low.1,low.2,bounds j y joint yv⟩

end IU873Whole

/-- Proposition §8.7.3, Equality after one jump. -/
theorem printed_equality_after_one_jump_8_7_3 (M : Model.{u}) : IU873.Printed M := by
  intro ad I a d H b law
  obtain ⟨size,_,_,D,_,hd,sub,_,_⟩ := IU873Whole.simultaneous_event ad d law
  exact ⟨size,(coins_ultra ad I a).2.2.2.1 D _ hd sub
    (fun v hv => ((event_mem I a H b v).mp hv).1)⟩
