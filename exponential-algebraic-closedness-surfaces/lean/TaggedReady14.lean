module
public import HeightAtlas14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Uniform.Trace14
open EAC.ResultI.Count.HP.Uniform.Exact14 Geo SurfaceCount SurfaceSigns Geo.VerticalPower14
variable {I : Type} [Fintype I]

def lifted (e : Equiv.Perm (Fin 3)) (f : (I → ℝ) → Space 2 → ℝ) (x : I → ℝ)
    (g : Space 2 → Space 2) (u : Space 2) := putL e (g u,f x (g u))

def Bank.liftB {b : Bool} (D : Bank b 2 2) (e : Equiv.Perm (Fin 3)) {f : (I → ℝ) → Space 2 → ℝ}
    (hf : SliceGraph b f) : Bank b 2 3 where
  Param := I ⊕ D.Param
  finite := by let _ := D.finite;infer_instance
  eval := fun q => lifted e f (q ∘ Sum.inl) (D.eval (q ∘ Sum.inr))
  form := by
    intro j;obtain ⟨k,rfl⟩ := e.surjective j
    cases k using Fin.cases with
    | zero =>
      intro α U x z y hx hz hy
      simp only [lifted,putL_coord,Local.put,Fin.cons_zero]
      exact D.pull_form hf hx hz hy
    | succ k =>
      intro α U x z y hx hz hy
      simp only [lifted,putL_coord,Local.put,Fin.cons_succ]
      exact D.form k (x := fun a => x a ∘ Sum.inr) (fun i => hx (.inr i)) hz hy

def Bank.lift (D : Bank false 2 2) (e : Equiv.Perm (Fin 3)) {f : (I → ℝ) → Space 2 → ℝ}
    (hf : SliceGraph false f) : Bank false 2 3 := D.liftB e hf

def liftCharts (e : Equiv.Perm (Fin 3)) (f : (I → ℝ) → Space 2 → ℝ) (W : Set (Space 2 → Space 2)) :=
  {g | ∃ x h, h ∈ W ∧ g = lifted e f x h}

theorem lift_catalogue_b {b : Bool} {e : Equiv.Perm (Fin 3)} {f : (I → ℝ) → Space 2 → ℝ}
    (hf : SliceGraph b f) {W : Set (Space 2 → Space 2)} (hw : Catalogue b W) :
    Catalogue b (liftCharts e f W) := by
  obtain ⟨N,D,hD⟩ := hw
  refine ⟨N,fun i => (D i).liftB e hf,?_⟩
  rintro _ ⟨x,g,hg,rfl⟩
  obtain ⟨i,p,hp⟩ := hD _ hg
  exact ⟨i,Sum.elim x p,congrArg (lifted e f x) hp⟩

theorem lift_catalogue {e : Equiv.Perm (Fin 3)} {f : (I → ℝ) → Space 2 → ℝ}
    (hf : SliceGraph false f) {W : Set (Space 2 → Space 2)} (hw : Catalogue false W) :
    Catalogue false (liftCharts e f W) := lift_catalogue_b hf hw

def AmbientReady {n : ℕ} (W : Set (Space 2 → Space n)) (m r K C : ℕ) (X : Set (Space n)) :=
  ∃ G : Fin K → Space 2 → Space n, ∀ z ∈ X, ∃ i, G i ∈ W ∧
    (∀ u, twice u → G i u ∈ X) ∧ (∃ u, cube u ∧ G i u = z) ∧
    (∀ u, twice u → ContDiffAt ℝ m (G i) u) ∧
    ∀ j a, a ∈ Ioo (0:ℝ) 2 → ∀ k ≤ r, ∀ t ∈ Ioo (0:ℝ) 2,
      |iteratedDeriv k (fun v => G i ![a,v] j) t| ≤ C

/-- Arbitrary finite smoothness and bounded genuine pure vertical jets of
*all three ambient coordinates* for the actual tagged real polynomial sheet.
The one fixed formula catalogue and both numerical bounds precede all x. -/
theorem tagged_ready (q : Equation I 2) (j : Fin 3)
    {F : (I → ℝ) → Set (Space 3)} (hF : Format false F) (hs : ∀ x, F x ⊆ sector q j x)
    (s : Tags q j) {r : ℕ} (hr : 0 < r) (m : ℕ) :
    ∃ W : Set (Space 2 → Space 3), Catalogue false W ∧
      ∃ K C, ∀ x, AmbientReady W m r K C (tagged q j F s x) := by
  let e := orientation j
  let T := tagged q j F s
  let f := sheetFn e T
  let D := sheetDomain q j F s
  have hf : SliceGraph false f := sheetFn_form e (tagged_format q j hF s)
  obtain ⟨W,hW,K,C,H⟩ := thom_ready q j hF hs s hr m
  refine ⟨liftCharts e f W,lift_catalogue hf hW,K,C,?_⟩
  intro x
  obtain ⟨base,hit⟩ := H x
  refine ⟨fun i => lifted e f x (base i),?_⟩
  intro z hz
  let v := baseAt e z
  have hz' : putL e (v,z (e 0)) ∈ T x := (rebuilt e z).symm ▸ hz
  have he : f x v = z (e 0) := tagged_value q j hs s x v _ hz'
  have hv : v ∈ D x := by change putL e (v,f x v) ∈ T x; rwa [he]
  obtain ⟨i,hi,dom,⟨u,hu,ev⟩,height,_,coords,smooth⟩ := hit v hv
  refine ⟨i,⟨x,base i,hi,rfl⟩,(fun u hu => dom u hu),⟨u,hu,?_⟩,?_,?_⟩
  · change putL e (base i u,f x (base i u)) = z
    rw [ev,he];exact rebuilt e z
  · intro u hu
    have ⟨hg,hh⟩ := smooth u hu
    exact (putL e).contDiff.contDiffAt.comp u (hg.prodMk hh)
  intro coord a ha k hk t ht
  obtain ⟨c,rfl⟩ := e.surjective coord
  cases c using Fin.cases with
  | zero => simpa only [lifted,putL_coord,Local.put,Fin.cons_zero] using height a ha k hk t ht
  | succ c => simpa only [lifted,putL_coord,Local.put,Fin.cons_succ] using coords c a ha k hk t ht
end EAC.ResultI.Count.HP.Uniform.Trace14
end
