import InternalNames16412

/-! The König step using actual internal power sets. If an injection
enumerated subsets of ω₁ × ω below K, choose a missing real in each row
of the corresponding bounded initial segment and assemble the diagonal. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
universe u
namespace IU16410.Spectrum
open ZFCModel
variable {M : ZFCModel.{u}} {g d a b : M.obj}

def Row (N : ZFCModel.{u}) (w B i y : N.obj) :=
  ∀ n, N.mem n w → (N.mem n y ↔ N.atPair B i n)

def Hit (N : ZFCModel.{u}) (w g i y j : N.obj) :=
  ∃ B, N.atPair g B j ∧ Row N w B i y

theorem miss (hc : M.Equinum (M.power M.omega) M.K)
    (hg : M.Map g d M.K) (inj : M.InjOn g d) (i : M.obj)
    (ha : M.mem a M.K) :
    ∃ y, M.mem y (M.power M.omega) ∧ ∀ j, M.mem j a → ¬ Hit M M.omega g i y j := by
  obtain ⟨r,hr⟩ := M.relate (M.power M.omega) a (push M.omega (push g (M.env i)))
    (fun s => Hit M (s 2) (s 3) (s 4) (s 0) (s 1)) (by unfold Hit Row; sets16410)
  apply Classical.byContradiction
  intro hn
  apply smaller (M := M) M.laws.K_spec.1.1 ha
  apply trans (M := M) (sym_bound (M := M) hc)
  apply disjoint_codes hr
  · intro y hy
    exact Classical.byContradiction fun bad => hn ⟨y,hy,fun j hj he => bad ⟨j,hj,he⟩⟩
  · rintro y z j hy hz _ ⟨B,hB,h⟩ ⟨C,hC,k⟩
    have e := inj _ _ (pair_domain hg hB).1 (pair_domain hg hC).1
      ((map_at hg hB).trans (map_at hg hC).symm)
    subst C
    apply M.laws.ext
    intro x
    constructor
    · intro hx
      have hw := (M.laws.power_spec _ _).mp hy _ hx
      exact (k x hw).mpr ((h x hw).mp hx)
    · intro hx
      have hw := (M.laws.power_spec _ _).mp hz _ hx
      exact (h x hw).mpr ((k x hw).mp hx)

theorem diagonal (hc : M.Equinum (M.power M.omega) M.K)
    (hd : M.Product M.omegaOne M.omega d) : ¬ M.AtMost (M.power d) M.K := by
  rintro ⟨g,hg,inj⟩
  obtain ⟨f,hf,_,_,cof⟩ := M.aleph_cofinal _ _
    ⟨M.laws.omegaOne_spec.1,.inr M.laws.omegaOne_spec.2.1⟩ M.laws.K_spec
  obtain ⟨r,hr⟩ := M.relate M.omegaOne (M.power M.omega) (push f (push M.omega (M.env g)))
    (fun s => ∀ a j, M.atPair (s 2) (s 0) a → M.mem j a →
      ¬ Hit M (s 3) (s 4) (s 0) (s 1) j) (by unfold Hit Row; sets16410)
  have chosen := select hr (by
    intro i hi
    obtain ⟨y,hy,h⟩ := miss (M := M) hc hg inj i (hf.2 i hi).1
    refine ⟨y,hy,?_⟩
    intro a j ha hj
    exact h j ((map_at hf ha).symm ▸ hj))
  obtain ⟨u,hu,avoid⟩ := chosen
  obtain ⟨B,hB⟩ := M.relate M.omegaOne M.omega (M.env u)
    (fun s => ∃ y, M.atPair (s 2) (s 0) y ∧ M.mem (s 1) y) (by sets16410)
  have hb : M.mem B (M.power d) :=
    (M.laws.power_spec _ _).mpr fun w hw => (hd w).mpr (hB.1 _ hw)
  obtain ⟨i,hi,hlt⟩ := cof _ (hg.2 _ hb).1
  apply avoid i hi _ _ (hf.2 _ hi).2 hlt
  refine ⟨B,(hg.2 _ hb).2,?_⟩
  intro n hn
  change M.mem n (M.app u i) ↔ M.atPair B i n
  rw [hB.2 i n hi hn]
  exact ⟨fun hx => ⟨_,(hu.2 _ hi).2,hx⟩,by
    rintro ⟨y,hy,hn'⟩
    change M.atPair u i y at hy; rw [map_at hu hy]; exact hn'⟩

theorem powers_large (E : CohenExtension.{u}) {l k : E.extension.obj}
    (hl : E.extension.InfiniteCard l) (hle : E.extension.sub l E.extension.K)
    (large : E.extension.sub E.extension.omegaTwo l)
    (hk : E.extension.Next E.extension.K k) :
    E.extension.Equinum (E.extension.power l) k := by
  let N := E.extension
  obtain ⟨k',hk',upper⟩ := successor_bound E
  obtain rfl := next_unique (M := N) hk hk'
  apply antisymm (M := N) (trans (M := N) (power_mono (M := N) (sub_bound (M := N) hle)) upper)
  apply Classical.byContradiction
  intro hn
  obtain ⟨d,hd⟩ := N.cartesian N.omegaOne N.omega
  have h₁ := sub_bound (M := N) (N.laws.omegaTwo_spec.1.1.1 _ N.laws.omegaTwo_spec.2.1)
  have h₀ := sub_bound (M := N) (N.laws.omegaOne_spec.1.1.1 _ N.laws.omegaOne_spec.2.1)
  have hu := trans (M := N) h₁ (sub_bound (M := N) large)
  have h := prod_le (M := N) hl hd hu (trans (M := N) h₀ hu)
  exact diagonal (M := N) (extension_continuum E) hd
    (trans (M := N) (power_mono (M := N) h) (below_next (M := N) hk hn))

end IU16410.Spectrum
