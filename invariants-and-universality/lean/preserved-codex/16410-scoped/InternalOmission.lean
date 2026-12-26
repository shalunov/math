import InternalCardinals
import InternalTopology

/-!
Internal reading of the omission input and the negative half of §16.4.10.
Quantification over a list requires a single internal graph giving all
group structures, not merely a set of external functions on that model.
-/
set_option autoImplicit false
set_option warningAsError true
universe u
namespace IU16410

variable {M : ZFCModel.{u}}

def GroupCode.code (H : GroupCode M) :=
  M.ordered H.carrier (M.ordered H.mul (M.ordered H.id H.inv))

structure HostList (N : ZFCModel.{u}) where
  index : N.obj
  entry : N.obj → GroupCode N
  graph : ∃ f B, N.Map f index B ∧ ∀ i, N.mem i index → N.app f i = (entry i).code

def SmallList (A : HostList M) (k : M.obj) :=
  M.AtMost A.index k ∧ ∀ i, M.mem i A.index → M.AtMost (A.entry i).carrier k

def ExactList (A : HostList M) (k : M.obj) :=
  M.Equinum A.index k ∧ ∀ i, M.mem i A.index → M.Equinum (A.entry i).carrier k

def FiniteSet (N : ZFCModel.{u}) (a : N.obj) : Prop :=
  ∃ n, N.mem n N.omega ∧ N.Equinum a n

/-- Internal primality by absence of a nontrivial factorization of a
finite cardinal. Two is singled out for the involution application. -/
def Prime (N : ZFCModel.{u}) (p : N.obj) : Prop :=
  p = N.two ∨ (N.mem p N.omega ∧ N.mem N.two p ∧
    ∀ a b d, N.mem a N.omega → N.mem b N.omega → N.Product a b d →
      N.Equinum p d → a = N.one ∨ b = N.one)

namespace GroupCode
variable (S : GroupCode M)

def subgroup (d : M.obj) : Prop :=
  M.sub d S.carrier ∧ M.mem S.id d ∧
    (∀ x, M.mem x d → M.mem (S.inverse x) d) ∧
    ∀ x y, M.mem x d → M.mem y d → M.mem (S.prod x y) d

def central (z : M.obj) : Prop :=
  M.mem z S.carrier ∧ ∀ x, M.mem x S.carrier → S.prod z x = S.prod x z

def comm (x y : M.obj) := S.prod (S.prod x y) (S.prod (S.inverse x) (S.inverse y))

def powerOne (x n : M.obj) : Prop :=
  ∃ f, M.Map f (M.succ n) S.carrier ∧ M.app f M.empty = S.id ∧
    (∀ j, M.mem j n → M.app f (M.succ j) = S.prod (M.app f j) x) ∧ M.app f n = S.id

/-- A central subgroup of size ≤ p containing all commutators gives both
the class bound and the required derived group bound. -/
structure Profile (θ p : M.obj) : Prop where
  size : M.Equinum S.carrier θ
  locallyFinite : ∀ F, M.sub F S.carrier → FiniteSet M F →
    ∃ d, S.subgroup d ∧ M.sub F d ∧ FiniteSet M d
  classAndDerived : ∃ d, S.subgroup d ∧ M.AtMost d p ∧
    (∀ z, M.mem z d → S.central z) ∧
    ∀ x y, M.mem x S.carrier → M.mem y S.carrier → M.mem (S.comm x y) d
  exponent : ∀ x, M.mem x S.carrier →
    (p = M.two → S.powerOne x (M.succ (M.succ M.two))) ∧ (p ≠ M.two → S.powerOne x p)
end GroupCode

def Avoids (S : GroupCode M) (A : HostList M) : Prop :=
  ∀ i, M.mem i A.index → ¬ ∃ f, Embedding S (A.entry i) f

/-- Model-level input from the small-receiver case of §16.4.8. -/
def CentralOmission (N : ZFCModel.{u}) : Prop :=
  ∀ δ k c θ p, N.InfiniteCard δ → N.InfiniteCard k → N.Equinum (N.power δ) k →
    N.Cofinality c k → N.mem c k → N.Next c θ → Prime N p →
    ∀ A : HostList N, SmallList A k →
      ∃ S : GroupCode N, S.Profile θ p ∧
        ∃ z, S.central z ∧ z ≠ S.id ∧ S.powerOne z p ∧
          ∀ i, N.mem i A.index → ∀ f, Hom S (A.entry i) f → N.app f z = (A.entry i).id

/-- General internal arithmetic and metric estimates. The cardinal
cofinality rule applies to any regular infinite index. -/
structure NegativeSources (N : ZFCModel.{u}) : Prop where
  omega_card : N.Card N.omega
  regular : N.Cofinality N.omegaOne N.omegaOne
  limit_cof : ∀ a k, N.InfiniteCard a → N.Cofinality a a →
    N.IsAleph a k → N.Cofinality a k
  metrizable_size : ∀ k, N.Equinum (N.power N.omega) k →
    ∀ G : GroupCode N, ∀ t, MetrizableSIN G t → WeightLE G t k → N.AtMost G.carrier k
  central : CentralOmission N

theorem small_of_equinum {X Y : M.obj} (he : M.Equinum X Y) : M.AtMost X Y := by
  obtain ⟨f, hf, hi, _⟩ := he
  exact ⟨f, hf, hi⟩

theorem guest_le {X : M.obj} (he : M.Equinum X M.omegaTwo) : M.AtMost X M.K := by
  obtain ⟨f, hf, hi, _⟩ := he
  have sub := M.laws.K_spec.1.1.1.1 _ (two_lt_K M)
  exact ⟨f, ⟨hf.1, fun x hx => ⟨sub _ (hf.2 x hx).1, (hf.2 x hx).2⟩⟩, hi⟩

theorem omitted_discrete (src : NegativeSources M) (hc : M.Equinum (M.power M.omega) M.K)
    {p : M.obj} (hp : Prime M p) (A : HostList M) (ha : SmallList A M.K) :
    ∃ S : GroupCode M, S.Profile M.omegaTwo p ∧ MetrizableSIN S (M.power S.carrier) ∧
      WeightLE S (M.power S.carrier) M.K ∧ Avoids S A := by
  have cf := src.limit_cof M.omegaOne M.K
    ⟨M.laws.omegaOne_spec.1, .inr M.laws.omegaOne_spec.2.1⟩ src.regular M.laws.K_spec
  obtain ⟨S, shape, z, hz, ne, _, kill⟩ :=
    src.central M.omega M.K M.omegaOne M.omegaTwo p ⟨src.omega_card, .inl rfl⟩
      M.laws.K_spec.1 hc cf (one_lt_K M) M.laws.omegaTwo_spec hp A ha
  refine ⟨S, shape, discreteSIN S, discreteWeightLE S (guest_le shape.size), ?_⟩
  intro i hi hem
  obtain ⟨f, hf, inj⟩ := hem
  exact ne (inj z S.id hz.1 S.unit_mem ((kill i hi f hf).trans hf.2.1.symm))

/-- In particular this handles every internal K-list of K-sized groups. -/
def DiscreteOmission (N : ZFCModel.{u}) : Prop :=
  ∀ p, Prime N p → ∀ A : HostList N, ExactList A N.K →
    ∃ S : GroupCode N, S.Profile N.omegaTwo p ∧
      MetrizableSIN S (N.power S.carrier) ∧ Avoids S A

theorem omission_exact (src : NegativeSources M) (hc : M.Equinum (M.power M.omega) M.K) :
    DiscreteOmission M := by
  intro p hp A ha
  obtain ⟨S, shape, hs, _, evades⟩ := omitted_discrete src hc hp A
    ⟨small_of_equinum ha.1, fun i hi => small_of_equinum (ha.2 i hi)⟩
  exact ⟨S, shape, hs, evades⟩

private theorem single_mem (a x : M.obj) : M.mem x (M.singleton a) ↔ x = a :=
  (M.laws.pair_spec _ _ _).trans ⟨fun h => h.elim id id, .inl⟩

private theorem one_entry (x y b : M.obj) (hy : M.mem y b) :
    ∃ f, M.Map f (M.singleton x) b ∧ M.app f x = y := by
  let f := M.singleton (M.ordered x y)
  have hxy : M.atPair f x y := (single_mem (M := M) _ _).mpr rfl
  have e : M.app f x = y := by
    apply M.laws.application _ _ _ hxy
    intro z hz
    exact (ordered_inj (M := M) ((single_mem (M := M) _ _).mp hz)).2
  refine ⟨f, ⟨?_, ?_⟩, e⟩
  · intro t ht
    refine ⟨x, (single_mem (M := M) _ _).mpr rfl, ?_⟩
    rw [e]
    exact (single_mem (M := M) _ _).mp ht
  · intro z hz
    rw [(single_mem (M := M) _ _).mp hz, e]
    exact ⟨hy, hxy⟩

def oneHost (H : GroupCode M) : HostList M where
  index := M.singleton M.empty
  entry := fun _ => H
  graph := by
    obtain ⟨f, hf, e⟩ := one_entry M.empty H.code (M.singleton H.code)
      ((single_mem (M := M) _ _).mpr rfl)
    refine ⟨f, _, hf, ?_⟩
    intro i hi
    rw [(single_mem (M := M) _ _).mp hi]
    exact e

theorem oneHost_small {H : GroupCode M} (hh : M.AtMost H.carrier M.K) :
    SmallList (oneHost H) M.K := by
  obtain ⟨f, hf, _⟩ := one_entry M.empty M.omega M.K (omega_lt_K M)
  refine ⟨⟨f, hf, ?_⟩, fun _ _ => hh⟩
  intro x y hx hy _
  exact ((single_mem (M := M) _ _).mp hx).trans ((single_mem (M := M) _ _).mp hy).symm

theorem negative_both (src : NegativeSources M) (hc : M.Equinum (M.power M.omega) M.K) :
    ¬ UniversalAbstract M M.K ∧ ¬ UniversalSIN M M.K := by
  have obstruction (H : GroupCode M) (hh : M.AtMost H.carrier M.K) :=
    omitted_discrete src hc (p := M.two) (.inl rfl) (oneHost H) (oneHost_small hh)
  have hi : M.mem M.empty (M.singleton M.empty) := (single_mem (M := M) _ _).mpr rfl
  constructor
  · intro existsH
    obtain ⟨H, card, univ⟩ := existsH
    obtain ⟨S, hs, _, _, no⟩ := obstruction H (small_of_equinum card)
    exact no M.empty hi (univ S (guest_le hs.size))
  · intro existsH
    obtain ⟨H, t, ht, hw, univ⟩ := existsH
    obtain ⟨S, _, hs, hweight, no⟩ := obstruction H (src.metrizable_size _ hc H t ht hw.1)
    obtain ⟨f, hf⟩ := univ S _ hs hweight
    exact no M.empty hi ⟨f, hf.1⟩

end IU16410

#print axioms IU16410.omitted_discrete
#print axioms IU16410.omission_exact
#print axioms IU16410.oneHost_small
#print axioms IU16410.negative_both
