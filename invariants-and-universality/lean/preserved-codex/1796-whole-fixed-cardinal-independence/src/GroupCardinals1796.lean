import TwoElement1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.Lower
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground IU1796.History Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

def GroupUniversal (M : ZFCModel.{0}) (C : GroupCode M → M.obj → Prop) :=
  ∃ H : GroupCode M, ∃ t, C H t ∧
    ∀ (G : GroupCode M) s, C G s → ∃ f, TopEmbedding G H s t f

def GroupExact (M : ZFCModel.{0}) (C : GroupCode M → M.obj → Prop) :=
  (∃ Z, M.Equinum Z (M.power M.K) ∧ GroupList M Z C) ∧
  (∀ Y, GroupList M Y C → M.AtMost (M.power M.K) Y) ∧ ¬ GroupUniversal M C

def NontrivialSystem (M : ZFCModel.{0}) (L : M.obj) :=
  WordSystem M L ∧ ∃ G : GroupCode M, Satisfies G L ∧ ∃ a, M.mem a G.carrier ∧ a ≠ G.id

def ExactGroups (M : ZFCModel.{0}) :=
  GroupExact M (MetricClass M (fun _ => True)) ∧
  GroupExact M (MetricClass M Abelian) ∧ GroupExact M (AllAbelian M) ∧
  ∀ L, NontrivialSystem M L → GroupExact M (MetricClass M (fun G => Satisfies G L))

theorem full_group_lists {C : GroupCode M → M.obj → Prop} (g : GroupUpper M C)
    (lower : ∀ Y, GroupList M Y C → M.AtMost (M.power M.K) Y) : GroupExact M C := by
  obtain ⟨Z,b,z⟩ := g
  refine ⟨⟨Z,antisymm b (lower _ z),z⟩,lower,?_⟩
  rintro ⟨H,t,h,p⟩
  let d := diagram H t
  have j : GroupList M (M.singleton d) C := by
    refine ⟨fun _ k => ⟨H,t,(singleton_read _ _ _).mp k,h⟩,?_⟩
    intro G s e
    obtain ⟨f,q⟩ := p G s e
    exact ⟨H,t,f,(singleton_read _ _ _).mpr rfl,q⟩
  exact no_power_injection M _ (ZFCModel.trans (lower _ j)
    (ZFCModel.trans (single_bound M.laws.infinity.1.1) (omega_le M.laws.K_spec.1)))

def Omits (M : ZFCModel.{0}) :=
  ∀ Z, HostFamily M Z → M.AtMost (M.power M.K) Z ∨ MissesPatterns M Z

theorem metric_exact {C : GroupCode M → Prop} (m : Omits M)
    (g : GroupUpper M (MetricClass M C)) (G : GroupCode M) {a : M.obj}
    (ha : M.mem a G.carrier) (ne : a ≠ G.id)
    (s : ∀ H : GroupCode M, (Abelian G → Abelian H) →
      (∀ L, Satisfies G L → Satisfies H L) → C H) :
    GroupExact M (MetricClass M C) := by
  apply full_group_lists g
  intro Z l
  obtain ⟨h,p⟩ := metric_hosts l
  rcases m _ h with b|o
  · exact b
  obtain ⟨H,t,j,w,u,v,e⟩ := group_omitted o G ha ne
  exact (e (p H t j w (s H u v))).elim

/-- All four quantifiers, separately. A direct product argument for
    varieties works with any nontrivial coefficient in the variety. -/
theorem exact_groups (m : Omits M) (up : AllUpperBounds M) : ExactGroups M := by
  obtain ⟨⟨g,a,l⟩,t,_⟩ := up
  obtain ⟨G,u,k,ne,_⟩ := boolean_coefficient M
  refine ⟨metric_exact m g G k ne (fun _ _ _ => trivial),
    metric_exact m a G k ne (fun _ j _ => j u),?_,?_⟩
  · apply full_group_lists t
    intro Z h
    obtain ⟨b,p⟩ := abelian_hosts h
    rcases m _ b with d|e
    · exact d
    obtain ⟨H,s,v,w,j,_,q⟩ := group_omitted e G k ne
    exact (q (p H s v w (j u))).elim
  rintro L ⟨r,H,v,b,hb,bn⟩
  exact metric_exact m (l L r) H hb bn (fun _ _ s => s L v)

end IU1796.Lower
