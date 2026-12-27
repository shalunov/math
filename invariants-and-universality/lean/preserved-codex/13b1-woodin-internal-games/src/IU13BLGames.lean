import IU13BLReflection
import IU13BLLiftTests

/-! Apply the same stationary reflection calculation independently to
the two signs. A failure of determinacy gives a counterplay against
each legal candidate on its own side. All tapes, tables, and responses
in this statement belong to the same membership interpretation. -/
namespace IU13B.ModelBT.Wadge.Projective
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
variable {M E : ZFCModel.{0}} (e : Inclusion M E)
  {F d k r x y a b n s t p q z u v i j W : M.obj}
open IU16410.ZFCModel.Columns13B1 IU13B1.Reflection
variable {B A S α h P : M.obj}
variable {I D H Q R T V C : M.obj}

def Counterplays (M : ZFCModel.{0}) (F d k r s : M.obj) :=
  (∀ H, token M M.omega H False →
    ∃ x e u v, real M x ∧ real M e ∧ real M u ∧ real M v ∧ M.sub u e ∧ M.sub v e ∧
      againstI M H x e u v ∧ Play M F d k r s x e u v) ∧
  (∀ H U V, token M M.omega H True → M.sub U H → M.sub V H →
    ∃ x e u v, real M x ∧ real M e ∧ real M u ∧ real M v ∧
      againstII M H U V x e u v ∧ (Stops M e ∨ Play M F d k s r x e u v))

theorem counterplays (w : words M F) (m : M.Map d F M.omega) (s : WF M F d W)
    (c : complement M (M.power M.omega) W I)
    (p : M.Product (M.power M.omega) (M.power M.omega) P)
    (a : M.sub A P) (cd : complement M P A D)
    (g : Defines M A (Hit M M.omega k R)) (t : Defines M D (Hit M M.omega k S))
    (bad : ¬determined M I A) : Counterplays M F d k R S := by
  constructor
  · intro H valid
    apply Classical.byContradiction
    intro no
    apply bad
    refine .inl ⟨H,valid,?_⟩
    intro x e u v hx he hu hv su sv z j
    exact no ⟨x,e,u,v,hx,he,hu,hv,su,sv,z,(win_iff w m s c p cd g t hx he hu hv).mp j⟩
  · intro H U V valid su sv
    apply Classical.byContradiction
    intro no
    apply bad
    refine .inr ⟨H,U,V,valid,su,sv,?_⟩
    intro x e u v hx he hu hv z
    apply Classical.byContradiction
    intro fail
    refine no ⟨x,e,u,v,hx,he,hu,hv,z,?_⟩
    exact ((lose_iff p cd he).mp fail).imp id
      (win_iff w m s c p (reverse_complement a cd) t g hx he hu hv).mp

theorem reflected_outcomes
    (bank : Bank13B2.output M M.omegaTwo M.omegaOne M.omega B)
    (cover : ∀ u, real M u → ∃ α, M.mem α M.omegaTwo ∧ Occurs M B α u)
    (s : Stationary M S)
    (la : LocalDefinitions M B S h k A) (ld : LocalDefinitions M B S h k D)
    (w : words M F) (m : M.Map d F M.omega) (wf : WF M F d W)
    (c : complement M (M.power M.omega) W I)
    (p : M.Product (M.power M.omega) (M.power M.omega) P)
    (a : M.sub A P) (cd : complement M P A D)
    (q : coded_payoff M P I A Q) (z : coded_payoff M P I D H) :
    Numbering M k ∧ SigmaTwo M A ∧ SigmaTwo M D ∧
    ∃ r t, real M r ∧ real M t ∧ Outcomes M F d k r t Q ∧ Outcomes M F d k t r H ∧
      (¬determined M I A → Counterplays M F d k r t) ∧
      (¬determined M I D → Counterplays M F d k t r) := by
  obtain ⟨N,r,hr,u⟩ := reflect_code bank cover s la
  obtain ⟨_,t,ht,v⟩ := reflect_code bank cover s ld
  have b : M.sub D P := fun _ h => ((cd _).mp h).1
  have rev := reverse_complement a cd
  exact ⟨N,(sigma_codes N p).mpr ⟨_,hr,u⟩,(sigma_codes N p).mpr ⟨_,ht,v⟩,
    r,t,hr,ht,outcomes w m wf c p a cd u v q,outcomes w m wf c p b rev v u z,
    counterplays w m wf c p a cd u v,counterplays w m wf c p b rev v u⟩

end IU13B.ModelBT.Wadge.Projective
