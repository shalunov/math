module
public import VectorRow14
public import StrongChart14
public import TaggedReady14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Geo.VectorRow14
open EAC.ResultI.Count.HP.Uniform Uniform.Trace14 Uniform.Product14
open HorizontalChain14 (strong_of_rect)
variable {M N : Set (Space 2 → Space n)}
theorem Refines.bind {m k b K C k' b' K' C' : ℕ} {G : Space 2 → Space n}
    (h : Refines M m k b K C G) (step : ∀ f∈M, RowState m k b C f → Refines N m k' b' K' C' f) :
    Refines N m k' b' (K*K') C' G := by
  classical
  obtain ⟨f,hf⟩ := h
  let good := fun i => f i ∈ M ∧ RowState m k b C (f i)
  have pick (i : Fin K) : ∃ g : Fin K' → Space 2 → Space n, good i → ∀ u, cube u → ∃ j,
      g j∈N ∧ RowState m k' b' C' (g j) ∧ (∀ z, cube z → ∃ p, cube p ∧ g j z = f i p) ∧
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
theorem iterate_rows [NeZero n] (un : Scalar flag) (t : ℕ) {M : Set (Space 2 → Space n)}
    (hM : Catalogue flag M) (m a b B : ℕ) (hm : a+b+t≤m) :
    ∃ N, Catalogue flag N ∧ ∃ K C, ∀ G ∈ M, RowState m a (b+t) B G →
      Refines N m (a+t) b K C G := by
  induction t generalizing M a B with
  | zero =>
    refine ⟨M,hM,1,B,fun G hg hs => ?_⟩
    exact ⟨fun _ => G,fun u hu => ⟨0,hg,hs,(fun z hz => ⟨z,hz,rfl⟩),u,hu,rfl⟩⟩
  | succ t ih =>
    obtain ⟨Q,hQ,K,C,h⟩  := catalogue_step un hM m a (b+t) B (by omega)
    obtain ⟨R,hR,L,D,hh⟩ := ih hQ (a+1) C (by omega)
    refine ⟨R,hR,K*L,D,fun G hG hS => ?_⟩
    have h1 := h G hG hS
    convert h1.bind hh using 1 <;> omega

/-- All inactive charts are padded by a genuine constant jet; no value control
is asserted merely from the unguarded coefficient table. -/
theorem row_to_strong {m r B : ℕ} {g : Space 2 → Space n} (hm : 2*r+1≤m)
    (h : RowState m r r B g) (hb : ∀u,cube u→inBox (g u)) (j : Fin n) :
    StrongJetBound r B (fun u => g u j) := by
  exact strong_of_rect ((coord_smooth h.1 j).lower hm) (fun u hu => hb u hu j) (h.2 j)


/-- A common order-2r vertical preparation for a vector plot in any fixed
finite target dimension gives an honest, uniformly bounded strong
two-parameter atlas, respecting the original image. -/
theorem prepared_to_strong [NeZero n] (un : Scalar flag) {M : Set (Space 2 → Space n)}
    (hM : Catalogue flag M) (r B : ℕ) :
    ∃ K C, ∀ G ∈ M,
      RowState (2*r+1) 0 (2*r) B G → (∀ z, cube z → inBox (G z)) →
      StrongCover 2 r K C (G '' {u | cube u}) := by
  obtain ⟨N,hN,K,C,H⟩ := iterate_rows un r hM (2*r+1) 0 r B (by omega)
  refine ⟨K,C,?_⟩
  intro G hG hg hbox
  have hre : Refines N (2*r+1) r r K C G := by
    simpa only [Nat.zero_add] using H G hG (by simpa only [two_mul] using hg)
  obtain ⟨L,hh⟩ := hre
  classical
  let good (i : Fin K) := (RowState (2*r+1) r r C (L i)) ∧ ∀ u, cube u → inBox (L i u)
  let T (i : Fin K) : Space 2 → Space n := if good i then L i else 0
  refine ⟨T,?_,?_⟩
  · intro i j
    by_cases h : good i
    · simpa [T,h] using row_to_strong le_rfl h.1 h.2 j
    have hz : StrongJetBound r C (fun _ : Space 2 => (0:ℝ)) := by
      refine ⟨by simp,fun _ _ => 0,?_,rfl,by simp⟩
      intro a ha x y hx hy _ t ht; simpa using hasDerivAt_const t (0:ℝ)
    simpa [T,h] using hz
  rintro _ ⟨u,hu,rfl⟩
  obtain ⟨i,_,hrow,hinside,v,hv,he⟩ := hh u hu
  have h : good i := ⟨hrow,fun t ht => by
    obtain ⟨p,hp,eq⟩ := hinside t ht
    rw [eq];exact hbox p hp⟩
  exact ⟨i,v,hv,by simpa [T,h] using he⟩

/-- A supplied C^m vertical atlas, rather than a single plot: the
preparatory count multiplies the new bound uniformly. -/
theorem ambient_strong [NeZero n] (un : Scalar flag) {M : Set (Space 2 → Space n)}
    (hM : Catalogue flag M) (r K B : ℕ) :
    ∃ L C, ∀ X : Set (Space n), (∀ z∈X,inBox z) → AmbientReady M (2*r+1) (2*r) K B X →
      StrongCover 2 r (K*L) C X := by
  classical
  obtain ⟨L,C,H⟩ := prepared_to_strong un hM r B
  refine ⟨L,C,?_⟩
  intro X hX hA
  obtain ⟨G,hg⟩ := hA
  let good (i : Fin K) := G i ∈ M ∧ RowState (2*r+1) 0 (2*r) B (G i) ∧
    ∀ u,cube u → inBox (G i u)
  have hz : StrongJetBound r C (fun _ : Space 2 => (0:ℝ)) := by
    refine ⟨by simp,fun _ _ => 0,?_,rfl,by simp⟩
    intro a ha x y hx hy _ t ht; simpa using hasDerivAt_const t (0:ℝ)
  have pick (i : Fin K) : ∃ f : Fin L → Space 2 → Space n,
      (∀ j a, StrongJetBound r C (fun u => f j u a)) ∧
      (good i → ∀ z ∈ G i '' {u | cube u}, ∃ j t, cube t ∧ f j t = z) := by
    by_cases hi : good i
    · obtain ⟨f,hf,hh⟩ := H (G i) hi.1 hi.2.1 hi.2.2
      exact ⟨f,hf,fun _ => hh⟩
    exact ⟨0,fun _ _ => hz,fun H => (hi H).elim⟩
  choose f hf hh using pick
  let e := finProdFinEquiv (m:=K) (n:=L)
  refine ⟨fun i => f (e.symm i).1 (e.symm i).2,fun i => hf _ _,?_⟩
  intro z hz'
  obtain ⟨i,hw,inside,⟨u,hu,eu⟩,hs,hv⟩ := hg z hz'
  have dt {v : Space 2} (h : cube v) : Uniform.Exact14.twice v :=
    fun j => ⟨(h j).1,(h j).2.trans (by norm_num)⟩
  have hi : good i := by
    refine ⟨hw,⟨fun v v' => hs v (dt v'),?_⟩,fun v v' => hX _ (inside v (dt v'))⟩
    intro j a ha b hb v v'
    obtain rfl : a=0 := by omega
    rw [←HorizontalChain14.vec_eq v,HorizontalChain14.word_iter]
    simpa only [iteratedDeriv_zero] using hv j _ (dt v' 0) b hb _ (dt v' 1)
  obtain ⟨j,t,ht,et⟩ := hh i hi z ⟨u,hu,eu⟩
  exact ⟨e (i,j),t,ht,by simpa only [e.symm_apply_apply] using et⟩

end EAC.ResultI.Count.HP.Geo.VectorRow14

