import IU1083Preservation

/-! Freeze the conventional instances for the independent results before
choosing any model. The additional list L, possibly empty, is requested
in each Cohen extension. -/
noncomputable section
namespace IU1083.FO
open IU1082 IUActualGroundForcing IUActualGroundForcing.Membership ZFSet
open InvariantsUniversality.JPCube (Cantor)
open Sentences

def Conclusions (L : List Instance) (M : Z) : Prop :=
  Arithmetic M ∧ Codes M ∧ TraceFragment M ∧ Price.Agreement M ∧
  OrdinaryNull M ∧ Price.carrier M = RandomRaw.carrier M ∧
  Price.relation M = RandomRaw.order M ∧
  (∀ T : Z, Price.table M T ↔ RandomRaw.Labels M T) ∧
  (∀ P : InternalForcing M, ∀ τ ∈ M, groundMembershipTable P τ ∈ M ∧
    ∀ G, Generic P G → ∀ p : P.Conditions, p.val ∈ val P G τ ↔
      ∃ q ∈ G, pair p.val q.val ∈ groundMembershipTable P τ) ∧
  (Countable (↥M) → ∃ B : Base M, Operations B ∧
    ∀ c : Cantor, Cohen M c → Adjoins M c (B.ext c) ∧ SameStructure M (B.ext c) ∧
      Satisfies (B.ext c) (theory L) ∧ Price.Agreement (B.ext c) ∧
      (∀ a : Code, a.raw ∈ M → Price.mass M a = Price.mass (B.ext c) a) ∧
      (FullZFC M → FullZFC (B.ext c)))

theorem independent (L : List Instance) : ∀ᶠ M in finiteZFC, Conclusions L M := by
  obtain ⟨K,_,k⟩ := cohen_conventional L
  filter_upwards [basic,arithmetic,codes,GroundTrace.traces,GroundTrace.agreement,
    operations,theory_holds K] with M b a d t h o u
  have neg (x : Code) (hx : x.raw ∈ M) : x.neg.raw ∈ M :=
    b.pair (b.trans.mem_trans (nat_omega 0) b.infinity) hx
  have meet (x y : Code) (hx : x.raw ∈ M) (hy : y.raw ∈ M) : (x.meet y).raw ∈ M := by
    apply neg
    apply b.pair (b.trans.mem_trans (nat_omega 1) b.infinity)
    simpa only [apply_ite Code.raw] using a.step _ (neg x hx) _ (neg y hy)
  refine ⟨a,d,t,h,ordinary M,Price.carrier_eq d,Price.relation_eq d meet neg,
    table_iff_labels d meet,?_,?_⟩
  · intro P τ hτ
    have w := ground_table P a.models hτ
    exact ⟨w.1,w.2.2⟩
  · intro hm
    obtain ⟨B,r⟩ := k M b.trans u hm
    exact ⟨B,o B,r⟩

def fixedInstances (L : List Instance) : List Instance :=
  Classical.choose (finite_iff.mp (independent L))

def fragment (L : List Instance := []) : List Formula := theory (fixedInstances L)

theorem closed_fragment (L : List Instance) :
    ∀ f ∈ fragment L, f.Scoped 0 ∧ f.Pure := closed _

theorem fixed_fragment (L : List Instance) (M : Z) (t : M.IsTransitive)
    (s : ∀ f ∈ fragment L, f.Realize M []) : Conclusions L M :=
  Classical.choose_spec (finite_iff.mp (independent L)) M (theory_sound _ t s)

theorem fragment_of_full {M : Z} (h : FullZFC M) (L : List Instance) :
    ∀ f ∈ fragment L, f.Realize M [] := full_satisfies h _

end IU1083.FO
