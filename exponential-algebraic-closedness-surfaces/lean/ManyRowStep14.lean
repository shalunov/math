module
public import ManyClockBank14
@[expose] public section
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace EAC.ResultI.Count.HP.Geo.ManyRow14
open EAC.ResultI.Count.HP.Uniform Uniform.Trace14 Uniform.Capture14 ManyJet14

def Refines (M : Set (Space (p+1)→Space n)) (m k b K C : ℕ) (G : Space (p+1)→Space n) :=
  ∃L : Fin K → Space (p+1) → Space n, ∀u,cube u → ∃i,L i∈M ∧ State m k b C (L i) ∧
    (∀ z,cube z → ∃ v,cube v ∧ L i z=G v) ∧ ∃v,cube v ∧ L i v=G u

theorem bank_range (D : Bank flag (p+1) n) : Catalogue flag (range D.eval) := by
  refine ⟨1,fun _ => D,?_⟩;rintro _ ⟨q,rfl⟩;exact ⟨0,q,rfl⟩

theorem bank_step [NeZero n] (un : Scalar flag) (D : Bank flag (p+1) n) (m k b B : ℕ) (hm : k+p*b+1≤m) :
    ∃ N, Catalogue flag N ∧ ∃ K C, ∀ q, State m k (b+1) B (D.eval q) →
      Refines N m (k+1) b K C (D.eval q) := by
  obtain ⟨V,hV,K,L,HH⟩ := probes un D m k b B hm
  obtain ⟨C,hC⟩ := scalar_rows k (L+1) B L (by omega)
  refine ⟨horizontalSet (range D.eval) V,catalogue (bank_range D) hV,K,C,?_⟩
  intro q hg
  obtain ⟨X,hX,hc⟩ := HH q hg
  let G := D.eval q
  refine ⟨fun i => G ∘ oneClock 0 (X i),?_⟩
  intro u hu
  obtain ⟨i,s,hs,es,mem,hi⟩ := hc (u 0) (hu 0)
  have hinside (z : Space (p+1)) (hz : cube z) : cube (oneClock 0 (X i) z) :=
    inside_clock (fun t ht => (hi t ht).1) hz
  refine ⟨i,⟨G,mem_range_self _,X i,mem,rfl⟩,⟨?_,?_⟩,
    fun z hz => ⟨_,hinside z hz,rfl⟩,Local.put s (Fin.tail u),put_cube hs (fun j => hu j.succ),?_⟩
  · intro z hz
    exact (hg.1 _ (hinside z hz)).comp z (smooth_clock (hX i _ (hz 0)).1)
  · intro j a ha d dd z hz
    let F := fun u => G u j
    let f := fun t => Uniform.SurfaceSigns.mixed F (trailing p d) (Function.update z 0 t)
    let l : Fin p → Fin (b+1) := fun v => ⟨d v,Nat.lt_succ_of_le (dd v)⟩
    have hx := hX i (z 0) (hz 0)
    have hc' := hi (z 0) (hz 0)
    have Hs := hinside z hz
    have hr : ContDiffAt ℝ (k+1 : ℕ) f (X i (z 0)) :=
      smooth_section (scalar_smooth hg.1 j) dd hm Hs
    have hx' : ContDiffAt ℝ (k+1 : ℕ) (X i) (z 0) :=
      hx.1.of_le (by exact_mod_cast (show k+1 ≤ m by omega))
    have hb' (a : ℕ) (_ : 1≤a) (ha' : a≤k+1) :
        |iteratedDeriv a (X i) (z 0)| ≤ (L+1 : ℕ) :=
      (hx.2 a (by omega)).trans (by exact_mod_cast Nat.le_succ L)
    have e0 (a : ℕ) : Uniform.SurfaceSigns.mixed F (W a d) (oneClock 0 (X i) z) =
        iteratedDeriv a f (X i (z 0)) := by
      change Uniform.SurfaceSigns.mixed F (List.replicate a 0 ++ trailing p d) (oneClock 0 (X i) z) = _
      rw [repeated]
      simp only [oneClock,Function.update_self,Function.update_idem,f]
    have lo (a : ℕ) (h' : a ≤ k) : |iteratedDeriv a f (X i (z 0))| ≤ B := by
      rw [← e0]
      exact hg.2 j a h' d (fun v => (dd v).trans (Nat.le_succ b)) _ Hs
    have hc' := hc'.2 (j,l) (Fin.tail z) (fun v => hz v.succ)
    change |deriv (X i) (z 0) * Uniform.SurfaceSigns.delta 0 (Uniform.SurfaceSigns.mixed F (W k d))
        (Local.put (X i (z 0)) (Fin.tail z))| ≤ L at hc'
    rw [←expand_clock] at hc'
    have ee : Uniform.SurfaceSigns.delta 0 (Uniform.SurfaceSigns.mixed F (W k d)) =
      Uniform.SurfaceSigns.mixed F (W (k+1) d) := rfl
    rw [ee,e0] at hc'
    have fin := hC f (X i) (z 0) hr hx' hb' lo hc' a ha
    change |Uniform.SurfaceSigns.mixed (F ∘ oneClock 0 (X i)) (List.replicate a 0 ++ trailing p d) z| ≤ C
    rw [repeated_clock F 0 (X i) a (trailing p d) tail_only]
    exact fin
  change G (oneClock 0 (X i) (Local.put s (Fin.tail u))) = G u
  apply congrArg G
  rw [expand_clock]
  change Local.put (X i s) (Fin.tail u) = u
  rw [es,ManyCapture14.put_tail]

theorem Refines.enlarge {M N : Set (Space (p+1) → Space n)} {m k b K C K' C' : ℕ}
    {G : Space (p+1) → Space n} (h : Refines M m k b K C G)
    (hs : M ⊆ N) (hk : K ≤ K') (hC : C ≤ C') : Refines N m k b K' C' G := by
  classical
  obtain ⟨L,H⟩ := h
  let e : Fin K ↪ Fin K' := Fin.castLEEmb hk
  let L' := Function.extend e L (fun _ => G)
  refine ⟨L',?_⟩
  intro u hu
  obtain ⟨i,hM,ha,hsub,hcov⟩ := H u hu
  have he : L' (e i) = L i := e.injective.extend_apply _ _ _
  refine ⟨e i,he ▸ hs hM,he ▸ ⟨ha.1,?_⟩,he ▸ hsub,he ▸ hcov⟩
  intro j a aa l ll z hz
  exact (ha.2 j a aa l ll z hz).trans (by exact_mod_cast hC)

/-- Uniform horizontal induction on fixed definable chart catalogues.
The quantifier order is catalogue and numerical bounds before the old plot
and its coefficients. Only the genuinely active new charts need be smooth. -/
theorem catalogue_step [NeZero n] (un : Scalar flag) {M : Set (Space (p+1) → Space n)} (hc : Catalogue flag M) (m k b B : ℕ)
    (hm : k+p*b+1 ≤ m) : ∃ N, Catalogue flag N ∧ ∃ K C, ∀ G ∈ M,
      State m k (b+1) B G → Refines N m (k+1) b K C G := by
  classical
  obtain ⟨n,D,hD⟩ := hc
  choose N hn K C H using fun i => bank_step un (D i) m k b B hm
  obtain ⟨K',hk⟩ := Finite.bddAbove_range K
  obtain ⟨C',hC⟩ := Finite.bddAbove_range C
  refine ⟨{g | ∃ i, g ∈ N i},finite_union N hn,K',C',?_⟩
  intro G hG hstate
  obtain ⟨i,p,rfl⟩ := hD G hG
  exact (H i p hstate).enlarge (fun _ hg => ⟨i,hg⟩) (hk (mem_range_self i)) (hC (mem_range_self i))

end EAC.ResultI.Count.HP.Geo.ManyRow14


