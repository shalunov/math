module
public import ManyStages14
public import TaggedReady14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Uniform.Trace14
open EAC.ResultI.Count.HP.Uniform.Exact14 Geo SurfaceCount SurfaceSigns Geo.VerticalPower14

def imageBank {b n} {I : Type} [Fintype I] (D : Bank b 2 2)
    {f : (I → ℝ) → Space 2 → Space n} (hf : ∀ j, SliceGraph b (fun x u => f x u j)) : Bank b 2 n where
  Param := I ⊕ D.Param
  finite := by let _ := D.finite;infer_instance
  eval := fun q => f (q ∘ Sum.inl) ∘ D.eval (q ∘ Sum.inr)
  form := by
    intro j α U x z y hx hz hy
    exact D.pull_form (f := fun x v => f x v j) (hf j) hx hz hy

def imageMaps {n} {I : Type} (f : (I → ℝ) → Space 2 → Space n) (M : Set (Space 2 → Space 2)) :=
  {g | ∃ x h, h ∈ M ∧ g = f x ∘ h}

theorem image_catalogue {b n} {I : Type} [Fintype I] {f : (I → ℝ) → Space 2 → Space n}
    (hf : ∀ j, SliceGraph b (fun x u => f x u j)) {M : Set (Space 2 → Space 2)} (hm : Catalogue b M) :
    Catalogue b (imageMaps f M) := by
  obtain ⟨N,D,hD⟩ := hm
  refine ⟨N,fun i => imageBank (D i) hf,?_⟩
  rintro _ ⟨x,g,hg,rfl⟩
  obtain ⟨i,q,hq⟩ := hD g hg
  exact ⟨i,Sum.elim x q,congrArg (fun h => f x ∘ h) hq⟩

theorem vparam_smooth (m r : ℕ) (s : Option Bool) (u : Space 2) : ContDiffAt ℝ m (vparam r s) u := by
  have P (j : Fin 2) : ContDiffAt ℝ m (fun z : Space 2 => z j) u :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) j).contDiff.contDiffAt
  apply contDiffAt_pi.mpr;intro j;fin_cases j
  · exact P 0
  change ContDiffAt ℝ m (fun z : Space 2 => (halfOffset s+halfSlope s*z 1)^r) u
  exact (contDiffAt_const.add (contDiffAt_const.mul (P 1))).pow _

/-- Vector-valued, arbitrary-codimension vertical preparation in either the
semialgebraic or the true principal-log language. One common atlas works
simultaneously in every component. Regularity need only hold relatively as
finite smooth germs at the active parameter; neither analyticity nor a
definable validity predicate on the parameters is assumed. -/
theorem tame_vector {b : Bool} (u : Scalar b) {I : Type} [Fintype I] {n : ℕ}
    {F : (I → ℝ) → Set (Space 2)} (hF : Format b F)
    {f : (I → ℝ) → Space 2 → Space n} (hf : ∀ j, SliceGraph b (fun x v => f x v j))
    {r : ℕ} (hr : 0 < r) (m P : ℕ) :
    ∃ M : Set (Space 2 → Space n), Catalogue b M ∧ ∃ K C, ∀ x,
      (∀ v ∈ F x, inBox v) → (∀ v ∈ F x, inBox (f x v)) →
      (∀ j v, v ∈ F x → ∃ h : Space 2 → ℝ, ContDiffAt ℝ (max m (r+1) : ℕ) h v ∧
        (fun w => f x w j) =ᶠ[𝓝[F x] v] h ∧ |SurfaceSigns.part h v 1| ≤ P) →
      AmbientReady M m r K C (f x '' F x) := by
  classical
  let W := (Finset.range (r+1)).image (fun k => List.replicate (k+1) (1 : Fin 2))
  have hw (k : ℕ) (hk : k ≤ r) : List.replicate (k+1) (1 : Fin 2) ∈ W :=
    Finset.mem_image.mpr ⟨k,Finset.mem_range.mpr (by omega),rfl⟩
  let N := max m (r+1)
  obtain ⟨M,S,hM,hS,K,B,L,C,H⟩ := many_stages u hF hf W (r := N+1) (by omega)
  obtain ⟨bound,hbound⟩ := finite_power hr (2*P)
  let J := Fin K × (Fin n → W → Fin 3) × Fin L × Option Bool
  let e := Fintype.equivFin J
  let Maps := verticalCharts r (chained M S)
  refine ⟨imageMaps f Maps,image_catalogue hf (vertical_catalogue (chain_catalogue hM hS)),Fintype.card J,bound,?_⟩
  intro x box hbox localG
  obtain ⟨base,g,jb,jg,hit⟩ := H x box
  let G (i : Fin K) (s : Fin n → W → Fin 3) (l : Fin L) := base i ∘ (twiceArg ∘ g i s l)
  let chart (j : J) := f x ∘ (G j.1 j.2.1 j.2.2.1 ∘ vparam r j.2.2.2)
  refine ⟨fun i => chart (e.symm i),?_⟩
  rintro z ⟨v,hv,rfl⟩
  obtain ⟨i,s,l,bi,ri,gt,_,guard,dom,⟨u0,hu0,ev⟩,_,gT,_,signs⟩ := hit v hv
  obtain ⟨side,t0,ht0,et0⟩ := vparam_cover hr hu0
  let j : J := (i,s,l,side)
  refine ⟨e j,?_⟩
  simp only [e.symm_apply_apply]
  have hd : ∀ w, twice w → G i s l w ∈ F x := dom
  have sm (w : Space 2) (hw : twice w) : ContDiffAt ℝ N (G i s l) w :=
    composed_smooth (Nat.lt_succ_self N) (fun a => (jb i a).2) (fun a => (jg i s l a).2) guard _ hw
  let y (k : Fin n) := fun w => f x (G i s l w) k
  have sy (k : Fin n) (w : Space 2) (hw : twice w) : ContDiffAt ℝ N (y k) w := by
    apply rel_smooth (f := fun v => f x v k) hd _ sm hw
    intro v hv;obtain ⟨h,hs,he,_⟩ := localG k v hv;exact ⟨h,hs,he⟩
  refine ⟨⟨x,G i s l ∘ vparam r side,⟨G i s l,⟨base i,bi,g i s l,ri,rfl⟩,side,rfl⟩,rfl⟩,
    (fun v hv => ⟨_,hd _ (vparam_inside hr side hv),rfl⟩),⟨t0,ht0,?_⟩,?_,?_⟩
  · change f x (G i s l (vparam r side t0)) = f x v;rw [et0,show G i s l u0 = v from ev]
  · intro w hw;apply contDiffAt_pi.mpr;intro k
    exact ((sy k _ (vparam_inside hr side hw)).of_le (by exact_mod_cast le_max_left m (r+1))).comp w (vparam_smooth m r side w)
  intro k a ha j hj t ht
  let Hf (a t : ℝ) := y k ![a,t]
  have sec (a t : ℝ) (ha : a ∈ Ioo (0:ℝ) 2) (ht : t ∈ Ioo (0:ℝ) 2) : ContDiffAt ℝ N (Hf a) t := by
    have HS : ContDiffAt ℝ N (fun z : ℝ => (![a,z] : Space 2)) t := by
      apply contDiffAt_pi.mpr;intro j;fin_cases j
      · exact contDiffAt_const
      exact contDiffAt_id
    exact (sy k _ (twice_vec ha ht)).comp t HS
  have full (a : ℝ) (ha : a ∈ Ioo (0:ℝ) 2) : ∀ j ≤ r, ∀ t ∈ Ioo (0:ℝ) 1,
      |iteratedDeriv j (fun z => Hf a (z^r)) t| ≤ bound := by
    apply hbound
    · intro t ht;exact hbox _ (hd _ (twice_vec ha ⟨ht.1,ht.2.trans (by norm_num)⟩)) k
    · intro t ht
      have dh := fibre_slope_bdd gt hd box (f := fun w => f x w k) (B := P) (fun v hv => by
        obtain ⟨h,hc,he,hs⟩ := localG k v hv
        have order : 1 ≤ max m (r+1) := (by omega)
        exact ⟨h,hc.differentiableAt (by exact_mod_cast (show max m (r+1) ≠ 0 by omega)),he,hs⟩) ha ht
      simpa only [Hf,y,G,Function.comp_apply,Nat.cast_mul,Nat.cast_ofNat] using dh
    · intro t ht;exact (sec a t ha ht).of_le (by exact_mod_cast (show r ≤ N by unfold N;omega))
    intro j _ hj
    obtain ⟨code,hcode⟩ := cut_fibre_sign (f := fun w => f x w k) gT (fun w q => (signs w q).2 k) (hw j hj) ha
    apply finite_iter_sign (c := code)
    · intro t ht;exact (sec a t ha ht).of_le (by exact_mod_cast (show j+1 ≤ N by unfold N;omega))
    intro t ht
    simpa only [vertical_iter,Hf,y,G,Function.comp_apply,Function.comp_def] using hcode t ht
  exact restore full side a ha j hj t ht
end EAC.ResultI.Count.HP.Uniform.Trace14
end
