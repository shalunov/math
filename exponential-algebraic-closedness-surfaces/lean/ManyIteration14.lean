module
public import ManyRowStep14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Geo.ManyRow14
open EAC.ResultI.Count.HP.Uniform Uniform.Trace14 Uniform.Product14 ManyJet14
variable {M N : Set (Space (p+1) → Space n)}
theorem Refines.bind {m k b K C k' b' K' C' : ℕ} {G : Space (p+1) → Space n}
    (h : Refines M m k b K C G) (step : ∀ f∈M, State m k b C f → Refines N m k' b' K' C' f) :
    Refines N m k' b' (K*K') C' G := by
  classical
  obtain ⟨f,hf⟩ := h
  let good := fun i => f i ∈ M ∧ State m k b C (f i)
  have pick (i : Fin K) : ∃ g : Fin K' → Space (p+1) → Space n, good i → ∀ u, cube u → ∃ j,
      g j∈N ∧ State m k' b' C' (g j) ∧ (∀ z, cube z → ∃ p, cube p ∧ g j z = f i p) ∧
      ∃ v, cube v ∧ g j v = f i u := by
    by_cases hg : good i
    · obtain ⟨g,hh⟩ := step (f i) hg.1 hg.2
      exact ⟨g,fun _ => hh⟩
    exact ⟨0,fun H => (hg H).elim⟩
  choose g hg using pick
  let e := finProdFinEquiv (m := K) (n := K')
  refine ⟨fun j => g (e.symm j).1 (e.symm j).2,fun u hu => ?_⟩
  obtain ⟨i,hi,hs,inside,v,hv,ev⟩ := hf u hu
  obtain ⟨j,hj,st,sub,w,hw,ew⟩ := hg i ⟨hi,hs⟩ v hv
  refine ⟨e (i,j),?_⟩;simp only [e.symm_apply_apply]
  refine ⟨hj,st,?_,w,hw,ew.trans ev⟩
  intro z hz
  obtain ⟨p,hp,ep⟩ := sub z hz
  obtain ⟨q,hq,eq⟩ := inside p hp
  exact ⟨q,hq,ep.trans eq⟩

/-- After t admissible sweeps, t units of vertical regularity have been spent
to gain t horizontal rows, uniformly in all input maps. -/
theorem iterate_rows [NeZero n] (un : Scalar flag) (t : ℕ) {M : Set (Space (p+1) → Space n)}
    (hM : Catalogue flag M) (m a b B : ℕ) (hm : a+p*(b+t)+t≤m) :
    ∃ N, Catalogue flag N ∧ ∃ K C, ∀ G ∈ M, State m a (b+t) B G →
      Refines N m (a+t) b K C G := by
  induction t generalizing M a B with
  | zero =>
    refine ⟨M,hM,1,B,fun G hg hs => ?_⟩
    exact ⟨fun _ => G,fun u hu => ⟨0,hg,hs,(fun z hz => ⟨z,hz,rfl⟩),u,hu,rfl⟩⟩
  | succ t ih =>
    obtain ⟨Q,hQ,K,C,h⟩  := catalogue_step un hM m a (b+t) B (by simp only [Nat.add_succ,Nat.mul_succ] at hm; omega)
    obtain ⟨R,hR,L,D,hh⟩ := ih hQ (a+1) C (by simp only [Nat.add_succ,Nat.mul_succ] at hm;omega)
    refine ⟨R,hR,K*L,D,fun G hG hS => ?_⟩
    have h1 := h G hG hS
    convert h1.bind hh using 1 <;> omega


def budget (p r : ℕ) := (p+1)*(2*r)+r+1

theorem state_strong {p n r m B : ℕ} {G : Space (p+1) → Space n} (hm : (p+1)*r+1≤m)
    (h : State m r r B G) (hbox : ∀u,cube u→inBox (G u)) (j : Fin n) :
    StrongJetBound r B (fun u => G u j) := by
  apply strong_of_words ((scalar_smooth h.1 j).lower hm) (fun u hu => hbox u hu j)
  intro a ha z hz
  exact h.2 j (a 0) (ha 0) (fun i => a i.succ) (fun i => ha i.succ) z hz

/-- Genuine arbitrary parameter dimension p+1. Exactly one geometric input
remains: a joint smooth plot parametrizing the right points and with attained
transverse derivatives through order 2r. All horizontal derivatives and
their formula and count uniformity are produced, not assumed. -/
theorem prepared_refines [NeZero n] (un : Scalar flag) {M : Set (Space (p+1) → Space n)}
    (hM : Catalogue flag M) (r B : ℕ) :
    ∃ N, Catalogue flag N ∧ ∃ K C, ∀ G∈M,
      State (budget p r) 0 (2*r) B G → Refines N (budget p r) r r K C G := by
  have hm : 0+p*(r+r)+r ≤ budget p r := by unfold budget; rw [Nat.succ_mul,two_mul]; omega
  obtain ⟨N,hN,K,C,H⟩ := iterate_rows un r hM (budget p r) 0 r B hm
  refine ⟨N,hN,K,C,fun G hG hg => ?_⟩
  simpa [two_mul] using H G hG (by simpa [two_mul] using hg)

/-- Retain the proof that active chart formulas preserve the original cube
image, and turn the genuine derivative words into the exact strong jet. -/
theorem chart_finish [NeZero n] (un : Scalar flag) {M : Set (Space (p+1) → Space n)}
    (hM : Catalogue flag M) (r B : ℕ) :
    ∃ K C, ∀ G∈M, State (budget p r) 0 (2*r) B G → (∀ z,cube z → inBox (G z)) →
      StrongCover (p+1) r K C (G '' {u|cube u}) := by
  obtain ⟨N,hN,K,C,H⟩ := prepared_refines un hM r B
  refine ⟨K,C,?_⟩
  intro G hG hg hb
  obtain ⟨L,hh⟩ := H G hG hg
  classical
  let good (i : Fin K) := (State (budget p r) r r C (L i)) ∧ ∀u,cube u → inBox (L i u)
  let T (i : Fin K) : Space (p+1) → Space n := if good i then L i else 0
  refine ⟨T,?_,?_⟩
  · intro i j
    by_cases h : good i
    · have hm : (p+1)*r+1 ≤ budget p r := by unfold budget; rw [two_mul,Nat.mul_add];omega
      simpa [T,h] using state_strong hm h.1 h.2 j
    have hz : StrongJetBound r C (fun _ : Space (p+1) => (0:ℝ)) := by
      refine ⟨by simp,fun _ _ => 0,?_,rfl,by simp⟩
      intro a ha x y hx hy _ t ht; simpa using hasDerivAt_const t (0:ℝ)
    simpa [T,h] using hz
  rintro _ ⟨u,hu,rfl⟩
  obtain ⟨i,_,hrow,hsub,v,hv,he⟩ := hh u hu
  have hi : good i := ⟨hrow,fun z hz => by obtain ⟨q,hq,eq⟩ := hsub z hz;rw [eq];exact hb q hq⟩
  exact ⟨i,v,hv,by simpa [T,hi] using he⟩

end EAC.ResultI.Count.HP.Geo.ManyRow14
