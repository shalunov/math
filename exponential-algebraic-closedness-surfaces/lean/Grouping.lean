module
public import Many
@[expose] public section
noncomputable section
open Set Metric Filter Topology
namespace EAC.ResultI

variable {ι : Type} {f g h : ℂ → ℂ}

/-- Equal polar principal parts. Regular values at the deleted point
are immaterial. -/
def SamePart (f g : ℂ → ℂ) : Prop :=
  ∃ u, AnalyticAt ℂ u 0 ∧ (f - g) =ᶠ[𝓝[≠] (0 : ℂ)] u

theorem SamePart.refl (f : ℂ → ℂ) : SamePart f f := by
  refine ⟨0,analyticAt_const,?_⟩
  rw [sub_self]

theorem SamePart.swap (h : SamePart f g) : SamePart g f := by
  obtain ⟨u,hu,he⟩ := h
  exact ⟨-u,hu.neg,by rw [← neg_sub]; exact he.neg⟩

theorem SamePart.chain (a : SamePart f g) (b : SamePart g h) : SamePart f h := by
  obtain ⟨u,hu,he⟩ := a
  obtain ⟨v,hv,he'⟩ := b
  exact ⟨u+v,hu.add hv,by rw [← sub_add_sub_cancel f g h]; exact he.add he'⟩

theorem SamePart.lead {d : ℕ} {a b : ℂ} (hl : SamePart f g)
    (hd : 0 < d) (ha : Leading f d a) (hb : Leading g d b) : a = b := by
  obtain ⟨u,hu,he⟩ := hl
  have ht : Tendsto (fun z => z^d * u z) (𝓝[≠] (0:ℂ)) (𝓝 0) := by
    simpa only [ContinuousWithinAt,Pi.mul_apply,Pi.pow_apply,id_eq,zero_pow hd.ne',zero_mul] using!
      ((continuousAt_id.pow d).mul hu.continuousAt).continuousWithinAt (s := {0}ᶜ)
  apply sub_eq_zero.mp
  apply tendsto_nhds_unique (Tendsto.sub ha hb)
  apply ht.congr'
  filter_upwards [he] with z hz
  rw [← hz,Pi.sub_apply,mul_sub]

theorem representatives (s : Finset ι) (p : ι → ℂ → ℂ) :
    ∃ π : ι → ι, (∀ i ∈ s, π i ∈ s ∧ SamePart (p i) (p (π i))) ∧
      ∀ i ∈ s, ∀ j ∈ s, SamePart (p i) (p j) → π i = π j := by
  classical
  let key (i : ι) := {j | j ∈ s ∧ SamePart (p i) (p j)}
  have hn (i) (hi : i ∈ s) : (key i).Nonempty := ⟨i,hi,SamePart.refl _⟩
  let pick (t : Set ι) (ht : t.Nonempty) := ht.some
  refine ⟨fun i => if hi : i ∈ s then pick (key i) (hn i hi) else i,?_,?_⟩
  · intro i hi
    simp only [dite_eq_left hi]
    exact (hn i hi).some_mem
  · intro i hi j hj he
    simp only [dite_eq_left hi,dite_eq_left hj]
    have hk : key i = key j := Set.ext fun k => and_congr_right fun _ =>
      ⟨he.swap.chain,he.chain⟩
    exact congrArg (fun t : {t : Set ι // t.Nonempty} => pick t.val t.property)
      (Subtype.ext hk : (⟨key i,hn i hi⟩ : {t : Set ι // t.Nonempty}) = ⟨key j,hn j hj⟩)

def blockCoeff (t : Finset ι) (b p : ι → ℂ → ℂ) (f : ℂ → ℂ) :=
  ∑ i ∈ t, term (b i) (p i - f)

theorem block_eq (t : Finset ι) (b p : ι → ℂ → ℂ) (f : ℂ → ℂ) :
    term (blockCoeff t b p f) f = exponentialSum t b p := by
  funext z
  simp only [blockCoeff,term,exponentialSum,Finset.sum_apply,Finset.sum_mul,Pi.sub_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [Complex.exp_sub,mul_assoc,div_mul_cancel₀ _ (Complex.exp_ne_zero _)]

theorem block_unit (t : Finset ι) (b p : ι → ℂ → ℂ) (f : ℂ → ℂ)
    (hb : ∀ i ∈ t, MeromorphicAt (b i) 0) (hp : ∀ i ∈ t, SamePart (p i) f)
    (hn : ¬ ∀ᶠ z in 𝓝[≠] (0 : ℂ), exponentialSum t b p z = 0) :
    UnitGerm (blockCoeff t b p f) := by
  have hm : MeromorphicAt (blockCoeff t b p f) 0 := by
    apply MeromorphicAt.sum
    intro i hi
    obtain ⟨u,hu,he⟩ := hp i hi
    refine ((hb i hi).mul hu.cexp.meromorphicAt).congr ?_
    filter_upwards [he] with z hz
    simp only [term,Pi.mul_apply,Function.comp_apply,hz]
  refine ⟨hm,(meromorphicOrderAt_ne_top_iff_eventually_ne_zero hm).mp ?_⟩
  intro ht
  apply hn
  rw [← block_eq t b p f]
  filter_upwards [meromorphicOrderAt_eq_top_iff.mp ht] with z hz
  simp [term,hz]
end EAC.ResultI
end
