import JoinTransfer824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2100000
open IU16410
namespace Brief824
universe u v
variable {N : Sets.{u}} {M : Sets.{v}} (j : Inner N M) {p x : N.obj}

/-- Existence of ideal elements and of common upper bounds is projected
back to the inner model. Downward closure uses the original oracle
absoluteness theorem. No choice of an upper bound function is needed. -/
theorem restrict_ideal (cp : code N p) (rx : real N x)
    (a : ideal M (j.i p) (j.i x)) : ideal N p x := by
  obtain ⟨q,cq,t⟩ := Swap.transpose j.inside cp
  have r := internal_transfer j
  have sx := (j.real_iff _).mpr rx
  have sw := Swap.lift j cp cq t
  have o := r.2.2.2.1 q
  have mem := (r.2.2.2.2 p cp).1 x
  obtain ⟨⟨y,ry,i⟩,down,bound⟩ := a
  refine ⟨?_,?_,?_⟩
  · have k := (Swap.test j.outside (j.code_iff _ |>.mpr cp) (o.mpr cq) sw ry sx).mpr i
    have e : Bad.exampleAt M (j.i q) (j.i x) false true := ⟨y,ry,iff_of_true k rfl⟩
    have g : Bad.exampleAt N q x false true := Classical.byContradiction fun no =>
      (Bad.same_test j cq rx false true).mpr no e
    obtain ⟨z,rz,w⟩ := g
    exact ⟨z,rz,(Swap.test j.inside cp cq t rz rx).mp (w.mpr rfl)⟩
  · intro b c rb rc bc ic
    exact (mem b rx rb).mp (down _ _ ((j.real_iff _).mpr rb) ((j.real_iff _).mpr rc)
      ((r.2.1 _ _ rb rc).mpr bc) ((mem c rx rc).mpr ic))
  · intro b c rb rc ib ic
    obtain ⟨z,rz,iz,bz,cz⟩ := bound _ _ ((j.real_iff _).mpr rb) ((j.real_iff _).mpr rc)
      ((mem b rx rb).mpr ib) ((mem c rx rc).mpr ic)
    have e := (Swap.test j.outside ((r.2.2.2.1 _).mpr cp) (o.mpr cq) sw rz sx).mpr iz
    obtain ⟨w,rw',iw,bw,cw⟩ := Run.descend_upper j cq rb rc rx ⟨z,rz,e,bz,cz⟩
    exact ⟨w,rw',(Swap.test j.inside cp cq t rw' rx).mp iw,bw,cw⟩

/-- Internal model transfer for the ideal laws and for each fixed cone
base. The eventual-membership premise may have no old base supplied. -/
theorem ideal_transfer (cp : code N p) :
    ((∀ x, real M x → ideal M (j.i p) x) → ∀ x, real N x → ideal N p x) ∧
    (∀ b r, real N b → real N r →
      ((∀ x, real M x → tle M (j.i b) x → I M (j.i p) x (j.i r)) ↔
       ∀ x, real N x → tle N b x → I N p x r) ∧
      ((∀ x, real M x → tle M (j.i b) x → ¬ I M (j.i p) x (j.i r)) ↔
       ∀ x, real N x → tle N b x → ¬ I N p x r)) ∧
    (∀ b, real N b →
      ((∀ x, real M x → tle M (j.i b) x → I M (j.i p) x x) ↔
       ∀ x, real N x → tle N b x → I N p x x)) ∧
    (cone N (fun x => I N p x x) → cone M (fun x => I M (j.i p) x x)) :=
  ⟨fun a _ rx => restrict_ideal j cp rx (a _ ((j.real_iff _).mpr rx)),
    fun _ _ rb rr => ⟨Run.section_cone j cp rb rr,Run.negative_cone j cp rb rr⟩,
    fun _ rb => Run.diagonal_cone j cp rb, Run.upward_diagonal j cp⟩
end Brief824
