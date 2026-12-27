import IU846Attainment

/-!
The choice of the combined test precedes the laws, the prior, each
component, and every competitor. No construction of the two individual
test codes is claimed here.
-/
open FirstOrder FirstOrder.Language IU841 IU841.Link
namespace IU846
universe u
variable {M : Type u} [Language.graph.Structure M] {d : Data M}
  {K N P Q R L T V U A B Z m e W X Y S a b : M}

/-- Reflection at actual test sections. The hypothesis of this lemma
concerns a single section, not success of a test on the whole tape space. -/
theorem sectionValue (h : d.Inputs K) (hl : d.fair L) (pn : d.prob d.Y N) (rep : d.represented N)
    (mp : MartinLaw d P) (bq : BaireLaw d Q)
    (c : Components d N P Q K W X Y S a b)
    (lr : d.largest K R) (ay : sub A d.Y) (na : ap N A d.O)
    (pa : ap P A d.I) (qa : ap Q A d.I)
    (ra : ap R A d.O) :
    W = R ∧ ∃ m e, ap W d.Y m ∧ d.plus m e d.I ∧ d.plus a b e ∧
      ap K A e ∧ reflects d K A W := by
  have sa : separating d N P Q A := ⟨ay,na,pa,qa⟩
  obtain ⟨v,_,av⟩ := Data.finite.val (d := d) h.prior.1 ay
  have reflected := exhaustAt h (finiteOps h) (regularity h) (protectedInputs h hl)
    lr pn mp.1 bq.1 (c.absolute h pn) (fun _ t =>
      (sublawTest h hl rep (smallProb h pn) t).1) sa ra
  have eq := restrictionUnique h c.first lr.1.1
    (c.restriction h mp.1 bq.1 sa) reflected.2.1
  obtain ⟨w,_,wm⟩ := c.first.val (subRefl d.Y)
  have off := c.restriction h mp.1 bq.1 sa
  exact ⟨eq,w,v,wm,Data.massIdentity h ay off wm av,c.rowValue h mp.1 bq.1 sa av,
    av,eq.symm ▸ reflected⟩

theorem evaluateComponents (h : d.Inputs K) (hl : d.fair L) (t : d.test L U)
    (pn : d.prob d.Y N) (rep : d.represented N)
    (mp : MartinLaw d P) (bq : BaireLaw d Q)
    (c : Components d N P Q K W X Y S a b)
    (dual : ∀ x, E x d.C → dualRow d P Q U x) :
    ∃ m e, d.plus a b e ∧ attained d L U N P Q K W m e := by
  obtain ⟨R,m,e,out⟩ := evaluateRows h hl t pn rep mp.1 bq.1 (c.absolute h pn) dual
  obtain ⟨A,_,sa,_⟩ := out.2.2.2.2.2.1
  obtain ⟨ka,reflected⟩ := out.2.2.2.2.1 A sa
  have eq := restrictionUnique h c.first reflected.1
    (c.restriction h mp.1 bq.1 sa) reflected.2.1
  exact ⟨m,e,c.rowValue h mp.1 bq.1 sa ka,eq.symm ▸ out⟩

def rawSuccess (d : Data M) (T V x : M) := oracleRow d T x ∧ categoryRow d V x

def reflectedAt (d : Data M) (N P Q K W U a b x : M) : Prop :=
  ∃ A m e, spec A (d.hit U x) ∧ separating d N P Q A ∧ ap K A e ∧
    d.plus a b e ∧ ap W d.Y m ∧ d.plus m e d.I ∧ d.largest K W ∧ reflects d K A W

/-- For *any* pair of internal tests. At each section where both raw
relations hold, the actual hit set is full for both laws. Off a single
null set it also reflects the missing mass and every represented competitor
dominated by K. Changing an arbitrary undominated competitor can require
changing the exceptional set. -/
theorem jointReflection (h : d.Inputs R) (hl : d.fair L) (q : DegreeMap d)
    (t : d.test L T) (v : d.test L V) :
    ∃ U, d.test L U ∧ d.covers U T ∧ d.covers U V ∧
    ∀ P Q, MartinLaw d P → BaireLaw d Q →
      (∀ x, E x d.C → rawSuccess d T V x → dualRow d P Q U x) ∧
      ∀ N, d.prob d.Y N → d.represented N →
        ∀ K W X Y S a b, d.prob d.Y K → Components d N P Q K W X Y S a b →
          d.AE L (fun x => rawSuccess d T V x → reflectedAt d N P Q K W U a b x) ∧
          ((∀ x, E x d.C → rawSuccess d T V x) →
            ∃ m e, d.plus a b e ∧ attained d L U N P Q K W m e) := by
  obtain ⟨J,shift,geom⟩ := budgets h hl
  obtain ⟨f,ff,ft,fv⟩ := h.twoTests t v
  obtain ⟨U,test,cu⟩ := Data.combineTests h.zf shift geom ff
  have tu := cu _ _ ft
  have vu := cu _ _ fv
  refine ⟨U,test,tu,vu,?_⟩
  intro P Q mp bq
  have read (x : M) (xc : E x d.C) (raw : rawSuccess d T V x) :=
    readRows h q mp bq tu vu xc raw.1 raw.2
  refine ⟨read,?_⟩
  intro N pn rep K W X Y S a b pk c
  have k : d.Inputs K := {h with prior := pk}
  refine ⟨?_,fun every => evaluateComponents k hl test pn rep mp bq c
    (fun x xc => read x xc (every x xc))⟩
  obtain ⟨D,ld,ae⟩ := actualEvents k hl test pn rep mp.1 bq.1 (c.absolute k pn)
  apply ae.mono
  rintro x xc ⟨A,ay,sa,na,ra,_⟩ raw
  obtain ⟨B,_,sb,pa,qa⟩ := read x xc raw
  obtain rfl := h.zf.unique sa sb
  obtain ⟨eq,m,e,wm,sum,ab,ka,ref⟩ :=
    sectionValue k hl pn rep mp bq c ld ay na pa qa ra
  exact ⟨A,m,e,sa,⟨ay,na,pa,qa⟩,ka,ab,wm,sum,eq.symm ▸ ld,ref⟩

end IU846
