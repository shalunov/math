import IU846Events

/-!
Uniform reflection at internal events. The exceptional set is fixed before
quantifying over the represented sublaws of the actual prior. The second
conclusion applies even to a separating event that was not a test section.
-/
open FirstOrder FirstOrder.Language IU841 IU841.Link
namespace IU846
universe u
variable {M : Type u} [Language.graph.Structure M] {d : Data M}
  {K P Q N A B L T R S Z : M}

theorem oneDifference (h : d.Inputs K) (F : d.FiniteOps) (reg : d.Regularity)
    (pn : d.prob d.Y N) (pp : d.prob d.Y P) (pq : d.prob d.Y Q)
    (ac : jointlyAC d N P Q K)
    (sa : separating d N P Q A) (sb : separating d N P Q B) :
    d.Null K (fun t => E t A ∧ ¬ E t B) := by
  obtain ⟨W,defW⟩ := difference h A B
  have wa : sub W A := fun t e => ((defW t).mp e).1
  have wy := subTrans wa sa.1
  have dis : ∀ t, E t W → ¬ E t B := fun _ e => ((defW _).mp e).2
  obtain ⟨v,nv,wv⟩ := Data.finite.val (d := d) pn.1 wy
  have zero := F.bottom _ nv (reg.mono _ pn.1 _ _ _ _ wv sa.2.1 wa)
  exact ⟨W,ac W (zero ▸ wv) (fullEq F pp sb.2.2.1 W wy dis reg)
    (fullEq F pq sb.2.2.2 W wy dis reg),fun t e => (defW t).mpr e⟩

theorem separationUnique (h : d.Inputs K) (F : d.FiniteOps) (reg : d.Regularity)
    (ideal : d.Ideals L K) (pn : d.prob d.Y N)
    (pp : d.prob d.Y P) (pq : d.prob d.Y Q)
    (ac : jointlyAC d N P Q K)
    (sa : separating d N P Q A) (sb : separating d N P Q B) :
    d.Null K (Data.apart (el A) (el B)) := by
  apply (ideal.merge (oneDifference h F reg pn pp pq ac sa sb)
    (oneDifference h F reg pn pp pq ac sb sa)).mono
  intro t ne
  by_cases a : E t A
  · exact .inl ⟨a,fun b => ne ⟨fun _ => b,fun _ => a⟩⟩
  · exact .inr ⟨Classical.byContradiction (fun b =>
      ne ⟨fun ha => (a ha).elim,fun hb => (b hb).elim⟩),a⟩

/-- The comparison is with every represented competitor, on every internal
set, using an actual restriction in the original model. -/
def reflects (d : Data M) (K A S : M) : Prop :=
  d.finite S ∧ Data.restrictOff K S A ∧ below S K ∧
    ∀ p, d.represented p →
      ((below p K ↔ below p S) ∧ (below p K → ap p A d.O))

theorem reflectAt (F : d.FiniteOps) (reg : d.Regularity)
    (pk : d.prob d.Y K) (lr : d.largest K R)
    (ay : sub A d.Y) (az : ap R A d.O) :
    ∃ S, reflects d K A S ∧ below R S := by
  obtain ⟨S,ls,off⟩ := F.restrict K A pk.1 ay
  have sk := Data.finite.restrictBound pk.1 reg off
  have rs := Data.supportedBound F pk.1 lr.1.1 lr.2.1 off ⟨A,az,fun _ e => e⟩
  refine ⟨S,⟨ls,off,sk,?_⟩,rs⟩
  intro p rp
  have lp : d.finite p := rp.1
  exact ⟨⟨fun pk' => lp.trans lr.1.1 (lr.2.2 _ rp pk') rs,
     fun ps => lp.trans ls ps sk⟩,
    fun pk' => lp.belowAc lr.1.1 F (lr.2.2 _ rp pk') _ az⟩

theorem exhaustAt (h : d.Inputs K) (F : d.FiniteOps) (reg : d.Regularity)
    (pr : d.Protected L) (lr : d.largest K R)
    (pn : d.prob d.Y N) (pp : d.prob d.Y P) (pq : d.prob d.Y Q)
    (ac : jointlyAC d N P Q K) (no : d.noHit L N) (sa : separating d N P Q A)
    (az : ap R A d.O) :
    reflects d K A R := by
  obtain ⟨S,hs,rs⟩ := reflectAt F reg h.prior lr sa.1 az
  have acs := offAC h F reg pn pp pq ac sa hs.1 hs.2.1
  have same := Data.exhaust F reg pr lr hs.1 hs.2.2.1 rs (no.transfer acs)
  have eq : R = S := by
    apply graphExt h.zf lr.1.1.1.1 hs.1.1.1
    intro b v
    constructor
    · intro rv
      obtain ⟨w,_,sw⟩ := hs.1.val (apTyped lr.1.1.1.1 rv).1
      exact (same _ _ _ rv sw).symm ▸ sw
    · intro sv
      obtain ⟨w,_,rw⟩ := Data.finite.val (d := d) lr.1.1 (apTyped hs.1.1.1 sv).1
      exact same _ _ _ rw sv ▸ rw
  exact eq.symm ▸ hs

end IU846
