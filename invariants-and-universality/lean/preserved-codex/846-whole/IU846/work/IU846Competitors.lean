import IU846Reflection
import IU841Attainment

/-! A single Borel exception for a fixed test, prior and represented input
suffices for all represented sublaws, without any hypothesis on the rows. -/
open FirstOrder FirstOrder.Language IU841 IU841.Link
namespace IU846
universe u
variable {M : Type u} [Language.graph.Structure M] {d : Data M}
  {K N P Q R L T A B Z m e : M}

theorem smallProb (h : d.Inputs K) (pn : d.prob d.Y N) :
    ∀ v, ap N d.Y v → le v d.I := by
  intro v nv
  rw [apUnique pn.1.1 nv pn.2]
  exact Data.num_le_refl h.unitCode.1

theorem uniformCompetitors (h : d.Inputs K) (hl : d.fair L) (test : d.test L T)
    (pn : d.prob d.Y N) (rep : d.represented N) :
    ∃ R, d.largest K R ∧ d.AE L (fun x => ∃ A S, sub A d.Y ∧ spec A (d.hit T x) ∧
      ap N A d.O ∧ ap R A d.O ∧ reflects d K A S ∧ below R S) := by
  obtain ⟨R,lr⟩ := comparison h K h.prior
  have small : ∀ v, ap R d.Y v → le v d.I := fun _ e => lr.2.1 _ _ _ e h.prior.2
  have both := (ideals h hl K h.prior.1).inter
    (sublawTest h hl rep (smallProb h pn) test).1 (sublawTest h hl lr.1 small test).1
  refine ⟨R,lr,both.mono ?_⟩
  rintro x _ ⟨⟨A,sa,az⟩,⟨B,sb,bz⟩⟩
  obtain rfl := h.zf.unique sa sb
  have ay : sub A d.Y := fun _ a => h.hitType ((sa _).mp a)
  obtain ⟨S,u,v⟩ := reflectAt (finiteOps h) (regularity h) h.prior lr ay bz
  exact ⟨A,S,ay,sa,az,bz,u,v⟩

theorem everySeparator (h : d.Inputs K) (hl : d.fair L)
    (pn : d.prob d.Y N) (rep : d.represented N)
    (pp : d.prob d.Y P) (pq : d.prob d.Y Q) (ac : jointlyAC d N P Q K)
    (lr : d.largest K R) (sa : separating d N P Q A) (az : ap R A d.O)
    (ka : ap K A e) (sb : separating d N P Q B) :
    ap K B e ∧ reflects d K B R := by
  have fac := finiteOps h
  have reg := regularity h
  have eq := separationUnique h fac reg (ideals h hl _ h.prior.1) pn pp pq ac sa sb
  obtain ⟨v,_,bv⟩ := Data.finite.val (d := d) h.prior.1 sb.1
  obtain ⟨w,_,bw⟩ := Data.finite.val (d := d) lr.1.1 sb.1
  have ez := fac.sameMass _ lr.1.1 A B _ _ az bw
    (eq.transfer (Data.finite.belowAc lr.1.1 h.prior.1 fac lr.2.1))
  have ev := fac.sameMass _ h.prior.1 A B _ _ ka bv eq
  exact ⟨ev.symm ▸ bv,exhaustAt h fac reg (protectedInputs h hl) lr pn pp pq ac
    (fun _ t => (sublawTest h hl rep (smallProb h pn) t).1) sb (ez.symm ▸ bw)⟩

theorem separatorOptimal (h : d.Inputs K) (hl : d.fair L)
    (lr : d.largest K R) (rm : ap R d.Y m) (sum : d.plus m e d.I)
    (ha : d.AB L K T A Z) (ke : ap K A e) : d.Optimal L K T e := by
  refine ⟨ha.1,?_,?_⟩
  · obtain ⟨J,ev,eq⟩ := h.hitEvent T
    apply Data.scoreOfRow eq
    apply constProb h hl K h.prior J ev e sum.2.1
    apply (Data.agreeMass h (finiteOps h) ha ke).mono
    intro x xc a
    have same : ap J x = d.hit T x := funext fun y =>
      propext ((eq x y).trans (and_iff_right xc))
    rw [same]
    exact a
  · intro V t
    have small : ∀ v, ap R d.Y v → le v d.I := fun _ a => lr.2.1 _ _ _ a h.prior.2
    obtain ⟨J,ev,eq,rz⟩ := h.eventIntegral L V R d.O (sublawTest h hl lr.1 small t).2
    obtain ⟨v,rv⟩ := rows h hl K h.prior.1 J ev
    obtain ⟨w,add,b⟩ := rowInterval h hl _ _ lr.1.1 h.prior lr.2.1 _ _ rm sum J ev _ _ rz rv
    have vw := plusUnique h add (plusZero h add.2.1)
    exact ⟨v,Data.scoreOfRow eq rv,vw.symm ▸ b⟩

end IU846
