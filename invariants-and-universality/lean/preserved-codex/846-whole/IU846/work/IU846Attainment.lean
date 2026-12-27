import IU846Competitors
import IU846Components

/-! Extract the same actual section simultaneously for all dominated
competitors. For an arbitrary represented probability an additional null set
may be necessary. The test and exceptional set in the first conclusion
remain fixed, and the second conclusion gives the *actual* event. -/
open FirstOrder FirstOrder.Language IU841 IU841.Link
namespace IU846
universe u
variable {M : Type u} [Language.graph.Structure M] {d : Data M}
  {K N P Q R L T V A B Z m e W X Y S a b : M}

def witnessFamily (d : Data M) (L T N P Q K : M) : Prop :=
  ∃ R, d.largest K R ∧ d.AE L (fun x => ∃ A, sub A d.Y ∧ spec A (d.hit T x) ∧
    ap N A d.O ∧ ap R A d.O ∧
    (∀ p, d.represented p → below p K → ap p A d.O) ∧
    (ap P A d.I → ap Q A d.I → ∀ e, ap K A e →
      ∀ B, separating d N P Q B → ap K B e ∧ reflects d K B R))

theorem actualEvents (h : d.Inputs K) (hl : d.fair L) (t : d.test L T)
    (pn : d.prob d.Y N) (rep : d.represented N)
    (pp : d.prob d.Y P) (pq : d.prob d.Y Q) (ac : jointlyAC d N P Q K) :
    witnessFamily d L T N P Q K := by
  obtain ⟨R,lr,ae⟩ := uniformCompetitors h hl t pn rep
  refine ⟨R,lr,ae.mono ?_⟩
  rintro x _ ⟨A,_,ay,sa,na,ra,rs,_⟩
  exact ⟨A,ay,sa,na,ra,fun _ rp pk => (rs.2.2.2 _ rp).2 pk,
    fun pa qa _ ka _ sb =>
      everySeparator h hl pn rep pp pq ac lr ⟨ay,na,pa,qa⟩ ra ka sb⟩

def attained (d : Data M) (L T N P Q K R m e : M) : Prop :=
  d.largest K R ∧ ap R d.Y m ∧ d.plus m e d.I ∧ d.Optimal L K T e ∧
  (∀ B, separating d N P Q B → ap K B e ∧ reflects d K B R) ∧
  (∃ A Z, separating d N P Q A ∧ d.AB L K T A Z ∧ d.result L T A Z K) ∧
  (∀ p, d.prob d.Y p → d.represented p → d.AE L (fun x =>
      ∃ B, spec B (d.hit T x) ∧ separating d N P Q B ∧ ap K B e ∧
        ap p B d.O ∧ reflects d K B R)) ∧
  (∃ J, d.event J ∧ (∀ x y, ap J x y ↔ E x d.C ∧ d.hit T x y) ∧
    d.row L K J e ∧ d.col L K J d.O ∧ d.gap L K J e)

theorem evaluateRows (h : d.Inputs K) (hl : d.fair L) (t : d.test L T)
    (pn : d.prob d.Y N) (rep : d.represented N)
    (pp : d.prob d.Y P) (pq : d.prob d.Y Q) (ac : jointlyAC d N P Q K)
    (dual : ∀ x, E x d.C → dualRow d P Q T x) :
    ∃ R m e, attained d L T N P Q K R m e := by
  have ideal := ideals h hl K h.prior.1
  obtain ⟨R,lr,ae⟩ := actualEvents h hl t pn rep pp pq ac
  obtain ⟨x,xc,A,ay,sa,na,_,_,all⟩ := h.witness hl ae
  obtain ⟨B,_,sb,pa,qa⟩ := dual x xc
  obtain rfl := h.zf.unique sa sb
  have sepA : separating d N P Q A := ⟨ay,na,pa,qa⟩
  obtain ⟨m,_,rm⟩ := Data.finite.val (d := d) lr.1.1 (subRefl d.Y)
  obtain ⟨e,_,ke⟩ := Data.finite.val (d := d) h.prior.1 ay
  have allB := all pa qa e ke
  have off := (allB A sepA).2.2.1
  have sum := Data.massIdentity h ay off rm ke
  have both : d.AE L (fun i => ∃ D, spec D (d.hit T i) ∧ separating d N P Q D) := by
    apply ae.mono
    rintro i ic ⟨D,dy,sd,nd,_⟩
    obtain ⟨G,_,sg,pd,qd⟩ := dual i ic
    obtain rfl := h.zf.unique sd sg
    exact ⟨D,sd,dy,nd,pd,qd⟩
  obtain ⟨Z,zb,zl,every⟩ := both
  have common : d.AB L K T A Z := by
    refine ⟨t,ay,zb,zl,?_⟩
    intro i ic iz
    obtain ⟨D,sd,sepD⟩ := every i ic iz
    apply h.nullToSame ideal
    apply (separationUnique h (finiteOps h) (regularity h) ideal pn pp pq ac sepD sepA).mono
    intro y ne eq
    exact ne ((sd y).symm.trans eq)
  have best := separatorOptimal h hl lr rm sum common ke
  have no : d.noHit L R := fun _ v =>
    (sublawTest h hl lr.1 (fun _ a => lr.2.1 _ _ _ a h.prior.2) v).1
  refine ⟨R,m,e,lr,rm,sum,best,allB,⟨A,Z,sepA,common,
    restrictionExtrema h hl common lr.1.1 lr.2.1 off no rm ke sum best⟩,?_,?_⟩
  · intro p prob rp
    have ae' : d.AE L (fun i => ∃ D, spec D (d.hit T i) ∧ separating d N P Q D) :=
      ⟨Z,zb,zl,every⟩
    apply (ideal.inter ae' (sublawTest h hl rp (smallProb h prob) t).1).mono
    rintro i _ ⟨⟨D,sd,sepD⟩,G,sg,gz⟩
    obtain rfl := h.zf.unique sd sg
    exact ⟨D,sd,sepD,(allB _ sepD).1,gz,(allB _ sepD).2⟩
  · obtain ⟨J,ev,eq,row⟩ := h.eventIntegral _ _ _ _ best.2.1
    have zero := hitColumn h hl h.prior.1 t ev eq
    exact ⟨J,ev,eq,row,zero,e,d.O,row,zero,.inr (plusZero h sum.2.1)⟩

end IU846
