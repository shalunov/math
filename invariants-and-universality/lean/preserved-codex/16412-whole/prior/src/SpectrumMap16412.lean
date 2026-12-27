import LeastCardinal16412
import ExactThreshold16412

/-! One member of the concrete model simultaneously codes the attained
minimum for all relevant cardinals, both unrestricted and at every prime.
The tag zero denotes arbitrary guests. All hosts remain unrestricted. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3400000
namespace IU16410.Spectrum
open ZFCModel
universe u

variable {M : ZFCModel.{u}} {l p b D f q : M.obj}

def Eligible (N : ZFCModel.{u}) (l p : N.obj) :=
  N.InfiniteCard l ∧ N.sub l N.K ∧ (p = N.empty ∨ Prime N p)

theorem prime_nat {p} (h : Prime M p) : M.mem p M.omega := by
  rcases h with rfl|h
  · exact M.laws.infinity.1.2 _ (M.laws.infinity.1.2 _ M.laws.infinity.1.1)
  · exact h.1

theorem prime_ne_zero {p} (h : Prime M p) : p ≠ M.empty := by
  rcases h with rfl|h
  · exact nonempty_set (M := M) ((M.mem_succ M.one M.one).mpr (.inr rfl))
  · exact nonempty_set (M := M) h.2.1

theorem mode_zero (N : ZFCModel.{u}) : mode N N.empty = unrestricted N :=
  funext fun _ => propext ⟨fun _ => trivial,fun _ => .inl rfl⟩

theorem mode_prime (hp : Prime M p) : mode M p = literalGuests M p :=
  funext fun _ => propext ⟨fun h => h.resolve_left (prime_ne_zero hp),Or.inr⟩

theorem Eligible.nat (h : Eligible M l p) : M.mem p M.omega :=
  h.2.2.elim (fun e => e.symm ▸ M.laws.infinity.1.1) prime_nat

def SpectrumDomain (N : ZFCModel.{u}) (D : N.obj) :=
  ∀ a, N.mem a D ↔ ∃ l p, a = N.ordered l p ∧ Eligible N l p

theorem domain_exists (N : ZFCModel.{u}) : ∃ D, SpectrumDomain N D := by
  obtain ⟨X,hX⟩ := N.cartesian (N.succ N.K) N.omega
  obtain ⟨D,hD⟩ := N.cut X (push N.empty (push N.omega (push N.one (push N.two (N.env N.K)))))
    (fun s => ∃ l p, s 0 = N.ordered l p ∧ (N.Card l ∧ (l = s 2 ∨ N.mem (s 2) l)) ∧
      N.sub l (s 5) ∧ (p = s 1 ∨ (p = s 4 ∨ (N.mem p (s 2) ∧ N.mem (s 4) p ∧
      ∀ a b d, N.mem a (s 2) → N.mem b (s 2) → N.Product a b d →
        N.Equinum p d → a = s 3 ∨ b = s 3))))
    (by repeat' first | apply D.card | apply D.product | apply D.equi | apply D.atom |
          apply D.sub | apply D.equal | apply D.orderedEq | apply D.imp | apply D.both |
          apply D.either | apply D.some | apply D.every)
  refine ⟨D,fun a => ⟨fun ha => ((hD a).mp ha).2,fun e => (hD a).mpr ⟨?_,e⟩⟩⟩
  obtain ⟨l,p,rfl,h⟩ := e
  apply (hX _).mpr
  refine ⟨l,p,(N.mem_succ _ _).mpr ?_,h.nat,rfl⟩
  rcases compare_ord (M := N) h.1.1.1 N.laws.K_spec.1.1.1 with he|he|he
  · exact .inr he
  · exact .inl he
  · exact (not_self N _ (h.2.1 _ he)).elim

structure SpectrumMap (N : ZFCModel.{u}) (b D f : N.obj) : Prop where
  domain : SpectrumDomain N D
  graph : N.Map f D (N.succ b)
  least : ∀ l p, Eligible N l p → Minimum (mode N p) l N.K (N.app f (N.ordered l p))

theorem spectrum_map (E : CohenExtension.{u}) {b : E.extension.obj}
    (hb : E.extension.Next E.extension.K b) :
    ∃ D f, SpectrumMap E.extension b D f := by
  let N := E.extension
  obtain ⟨D,hD⟩ := domain_exists N
  obtain ⟨r,hr⟩ := N.relate D (N.succ b) (push N.empty (push N.omega
    (push N.two (push (N.succ (N.succ N.two)) (N.env N.K)))))
    (fun s => ∃ l p, s 0 = N.ordered l p ∧
      LeastTest N (s 2) (s 3) (s 4) (s 5) p l (s 6) (s 1))
    (by repeat' first | apply dLeastTest | apply ZFCModel.D.orderedEq | apply ZFCModel.D.both | apply ZFCModel.D.some)
  change N.Rel D (N.succ b) r (fun a q => ∃ l p, a = N.ordered l p ∧
    LeastTest N N.empty N.omega N.two (N.succ (N.succ N.two)) p l N.K q) at hr
  obtain ⟨f,hf,val⟩ := select hr (by
    intro a ha
    obtain ⟨l,p,rfl,h⟩ := (hD _).mp ha
    obtain ⟨q,hq,minimal⟩ := minimum_all E hb l p h.2.1 h.nat
    exact ⟨q,hq,l,p,rfl,(least_test h.nat).mpr minimal⟩)
  refine ⟨D,f,hD,hf,?_⟩
  intro l p h
  obtain ⟨l',p',e,t⟩ := val _ ((hD _).mpr ⟨l,p,rfl,h⟩)
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := N) e
  exact (least_test h.nat).mp t

def AllValues (N : ZFCModel.{u}) (f l q : N.obj) : Prop :=
  N.app f (N.ordered l N.empty) = q ∧ ∀ p, Prime N p → N.app f (N.ordered l p) = q

theorem SpectrumMap.values (h : SpectrumMap M b D f) (hi : M.InfiniteCard l)
    (hk : M.sub l M.K) : AllValues M f l q ↔ ExactAt M l q := by
  have univ := h.least l _ ⟨hi,hk,.inl rfl⟩
  rw [mode_zero] at univ
  have res (p) (hp : Prime M p) :
      Minimum (literalGuests M p) l M.K (M.app f (M.ordered l p)) := by
    have a := h.least l p ⟨hi,hk,.inr hp⟩
    rw [mode_prime hp] at a
    exact a
  constructor
  · rintro ⟨u,r⟩
    exact ⟨u ▸ univ,fun p hp => r p hp ▸ res p hp⟩
  · rintro ⟨u,r⟩
    exact ⟨minimum_unique univ u,fun p hp => minimum_unique (res p hp) (r p hp)⟩

theorem SpectrumMap.small (h : SpectrumMap M b D f) (hc : M.Equinum (M.power M.omega) M.K)
    (hi : M.InfiniteCard l) (hk : M.sub l M.K) (hl : M.sub l M.omegaOne) :
    AllValues M f l M.one :=
  (h.values hi hk).mpr (exact_at (small_spectrum (M := M) hc hi hl))

end IU16410.Spectrum
