import TailFilter1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {U f L n k' : M.obj}

def Probe (M : ZFCModel.{0}) (L n i x : M.obj) :=
  ∃ a, a = M.ordered n i ∧ M.atPair L a x

def PrefixHit (M : ZFCModel.{0}) (L i k x : M.obj) :=
  ∀ n, M.mem n k → Probe M L n i x

def BestFit (M : ZFCModel.{0}) (X L i x : M.obj) :=
  ∀ k, M.mem k i → (∃ y, M.mem y X ∧ PrefixHit M L i k y) → PrefixHit M L i k x

theorem fit (M : ZFCModel.{0}) (X L : M.obj) (ne : ∃ x, M.mem x X) :
    ∃ f, M.Map f M.omega X ∧ ∀ i, M.mem i M.omega → BestFit M X L i (M.app f i) := by
  obtain ⟨A,h⟩ := M.relate M.omega X (push X (M.env L))
    (fun s => BestFit M (s 2) (s 3) (s 0) (s 1))
    (by unfold BestFit PrefixHit Probe; sets16410)
  change M.Rel M.omega X A (BestFit M X L) at h
  apply ZFCModel.select h
  intro i hi
  obtain ⟨P,p⟩ := M.relate i X (push X (push L (M.env i)))
    (fun s => (∃ y, M.mem y (s 2) ∧ PrefixHit M (s 3) (s 4) (s 0) y) →
      PrefixHit M (s 3) (s 4) (s 0) (s 1)) (by unfold PrefixHit Probe; sets16410)
  change M.Rel i X P (fun k x => (∃ y, M.mem y X ∧ PrefixHit M L i k y) → PrefixHit M L i k x) at p
  apply finite_tests (finite_nat hi) p ne
  intro k x hk hx
  by_cases l : (∃ y, M.mem y X ∧ PrefixHit M L i k y) → PrefixHit M L i k x
  · exact ⟨x,hx,l,fun _ _ a => a⟩
  have m : ∃ y, M.mem y X ∧ PrefixHit M L i k y :=
    Classical.byContradiction (fun d => l (fun e => (d e).elim))
  obtain ⟨y,hy,t⟩ := m
  refine ⟨y,hy,fun _ => t,?_⟩
  intro j hj v e
  rcases M.omega_ord.2.2 _ _ (M.omega_ord.1 _ hi _ hj) (M.omega_ord.1 _ hi _ hk) with rfl|jk|kj
  · exact t
  · exact fun _ a => t _ (M.omega_ord.2.1 _ (M.omega_ord.1 _ hi _ hk) _ jk _ a)
  · exact (l (fun _ _ a => v e _ (M.omega_ord.2.1 _ (M.omega_ord.1 _ hi _ hj) _ kj _ a))).elim

theorem simultaneous_prefix (u : MaxFIP M M.omega U) (m : M.Map f M.omega X)
    (hk : M.mem k M.omega)
    (v : ∀ n, M.mem n k → Large M U (fun i => Probe M L n i (M.app f i))) :
    Large M U (fun i => PrefixHit M L i k (M.app f i)) := by
  obtain ⟨P,p⟩ := M.relate k U (push L (M.env f))
    (fun s => ∀ i x, M.mem i (s 1) → M.atPair (s 3) i x → Probe M (s 2) (s 0) i x)
    (by unfold Probe; sets16410)
  change M.Rel k U P (fun n B => ∀ i x, M.mem i B → M.atPair f i x → Probe M L n i x) at p
  obtain ⟨B,h,e⟩ := finite_tests (finite_nat hk) p ⟨_,u.top⟩ (by
    intro n A hn ha
    obtain ⟨C,t,g⟩ := v _ hn
    obtain ⟨D,d,j,o⟩ := u.inter ha t
    refine ⟨D,d,?_,fun _ _ a _ _ l => a _ _ (j _ l)⟩
    intro i x hi hx
    rw [← map_at m hx]
    exact g _ (o _ hi))
  exact ⟨B,h,fun i hi n hn => e _ hn _ _ hi (m.2 _ (u.sub h _ hi)).2⟩

/-- Internal diagonal choice, for every internal countable sequence
    of coordinate tests. No external enumeration is used. -/
theorem diagonal (u : FreeOmega M U) (ne : ∃ x, M.mem x X)
    (v : ∀ k, M.mem k M.omega → ∃ f, M.Map f M.omega X ∧
      ∀ n, M.mem n k → Large M U (fun i => Probe M L n i (M.app f i))) :
    ∃ f, M.Map f M.omega X ∧ ∀ n, M.mem n M.omega →
      Large M U (fun i => Probe M L n i (M.app f i)) := by
  obtain ⟨f,m,h⟩ := fit M X L ne
  refine ⟨f,m,?_⟩
  intro n hn
  have k := M.laws.infinity.1.2 _ hn
  obtain ⟨g,t,p⟩ := v _ k
  obtain ⟨B,b,e⟩ := (u.tails _ k).both (simultaneous_prefix u.ultra t k p) u.ultra
  refine ⟨B,b,?_⟩
  intro i hi
  have a := u.ultra.sub b _ hi
  exact h _ a _ (e _ hi).1 ⟨_,(t.2 _ a).1,(e _ hi).2⟩ _ ((M.mem_succ _ _).mpr (.inr rfl))

end IU1796.History
