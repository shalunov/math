module
public import PlanarImage14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Uniform.VectorPivot14
open Geo SurfaceCount SurfaceSigns Product14 Generic14 Trace14 Capture14 Exact14
variable {I : Type} [Fintype I] {n r : ℕ}
def Named {A : Type} (b : Bool) (Good : A → Prop) (r : ℕ) (S : A → Set (Space n)) :=
  ∃ W, Catalogue b W ∧ ∃ K B : ℕ, ∀ x, Good x → Guard W r K B (S x)
theorem named_gather {J A : Type} [Fintype J] {S : J → A → Set (Space n)} {T : A → Set (Space n)}
    {b : Bool} {good : A → Prop} (h : ∀ j, Named b good r (S j))
    (sub : ∀ x, good x → ∀ j, S j x ⊆ T x)
    (hs : ∀ x, good x → ∀ z ∈ T x, ∃ j, z ∈ S j x) : Named b good r T := by
  classical
  choose W hw k a H using h
  obtain ⟨B,hB⟩ := Finite.bddAbove_range a
  exact ⟨_,finite_union W hw,Fintype.card (Σ j, Fin (k j)),B,fun x hx =>
    gather_bank (num := k) (fun j => S j x) W (fun j => (H j x hx).increase (hB (mem_range_self j))) (sub x hx) (hs x hx)⟩
theorem named_pair {A : Type} {S T R : A → Set (Space n)} {b : Bool} {good : A → Prop}
    (ha : Named b good r S) (hb : Named b good r T)
    (sa : ∀ x, good x → S x ⊆ R x) (sb : ∀ x, good x → T x ⊆ R x)
    (h : ∀ x, good x → ∀ z ∈ R x, z ∈ S x ∨ z ∈ T x) : Named b good r R := by
  apply named_gather (S := fun (j : Bool) => cond j S T)
  · intro j;cases j
    · exact hb
    exact ha
  · intro x hx j;cases j
    · exact sb x hx
    exact sa x hx
  intro x hx z hz;rcases h x hx z hz with a|b
  · exact ⟨true,a⟩
  exact ⟨false,b⟩
def curveBank {b : Bool} {F : (I → ℝ) → ℝ → Space n} (hf : Curve b F) (r : ℕ) : Bank b 2 n where
  Param := I ⊕ Bool
  finite := inferInstance
  eval p u := F (p ∘ Sum.inl) (p (.inr false) + p (.inr true)*(u 0)^r)
  form j := by
    intro α U p u y hp hu hy
    exact hf j (x := fun a => p a ∘ Sum.inl) (fun k => hp (.inl k))
      (Ruled.add_term (hp (.inr false)) (Ruled.mul_term (hp (.inr true)) (pow_term (hu 0) r))) hy
def constVec (b : Bool) (n : ℕ) : Bank b 2 n where
  Param := Fin n
  finite := inferInstance
  eval p _ := p
  form j := by intro α U p _ y hp _ hy; exact eq (hp j) hy
theorem named_curve {b : Bool} (un : Scalar b) {F : (I → ℝ) → ℝ → Space n}
    (hf : Curve b F) {P : (I → ℝ) → ℝ → Prop} (hP : Test b P) (hr : 0 < r) :
    Named b (fun x => ∀ t, P x t → inBox (F x t)) r (fun x => Span (F x) (P x)) := by
  let bank : Fin 2 → Bank b 2 n := ![constVec b n,curveBank (F := walk F) (walk_form hf) r]
  let W : Set (Space 2 → Space n) := {g | ∃ i q, (bank i).eval q = g}
  obtain ⟨K,H⟩ := Trace14.uniform_curves un hf hP r
  obtain ⟨B,Q⟩ := profile_jet hr (speed n)
  refine ⟨W,⟨2,bank,fun _ h => h⟩,K,B,fun x hx => ?_⟩
  obtain ⟨D,hD⟩ := H x hx
  let g (i : Fin K) (v : Space 2) (j : Fin n) := (D i).val j 0 ((v 0)^r)
  refine ⟨g,fun i j => pull0_jet (Q _ ((D i).property j)),?_⟩
  intro z hz
  obtain ⟨i,t,ht,he,hin,rp⟩ := hD _ hz
  obtain ⟨v,hv,ev⟩ := power_onto hr ht
  refine ⟨i,?_,fun s hs => hin _ (pow_open hr (hs 0)),fun _ => v,fun _ => hv,?_⟩
  · rcases rp with ⟨c,he⟩|⟨q,a,d,he⟩
    · exact ⟨0,c,funext fun s => (he ((s 0)^r)).symm⟩
    exact ⟨1,Sum.elim q (fun k => if k then d else a),funext fun s => (he ((s 0)^r)).symm⟩
  funext j;change (D i).val j 0 (v^r) = _;rw [ev,he]
theorem named_one {b : Bool} {p : ℕ} {F : (I → ℝ) → Set (Space p)} (hF : Format b F)
    {f : (I → ℝ) → Space p → Space n} (hf : ∀ j, SliceGraph b (fun x v => f x v j))
    (u : Scalar b) (hr : 0 < r) :
    Named b (fun x => DimLE 1 (F x) ∧ ∀ z ∈ F x, inBox (f x z)) r (fun x => f x '' F x) := by
  classical
  obtain ⟨N,g,hg,covers⟩ := Ruled.param_curves u hF
  let G (i : Fin N) (x : I → ℝ) (t : ℝ) := f x (g i x t)
  let P (i : Fin N) (x : I → ℝ) (t : ℝ) := g i x t ∈ F x
  have hG (i : Fin N) : Curve b (G i) := by
    intro j α U x t y hx ht hy
    apply Ruled.plug_curve (hg i) hx ht (fun a z => f (x a) z j = y a)
    exact hf j (fun k => old (hx k) p) (freshV b U p) (old hy p)
  have hP (i : Fin N) : Test b (P i) := by
    intro α U x t hx ht
    apply Ruled.plug_curve (hg i) hx ht (fun a z => z ∈ F (x a))
    exact evalFormat hF (x := fun a => x a.1) (fun k => old (hx k) p) (freshV b U p)
  apply named_gather (S := fun i x => Span (G i x) (P i x))
  · intro i
    obtain ⟨W,hW,K,B,H⟩ := named_curve u (hG i) (hP i) hr
    exact ⟨W,hW,K,B,fun x hx => H x (fun t ht => hx.2 _ ht)⟩
  · rintro x _ i z ⟨t,_,ht,rfl⟩;exact ⟨g i x t,ht,rfl⟩
  rintro x hx z ⟨v,hv,rfl⟩
  obtain ⟨i,t,ht,et⟩ := covers x hx.1 v hv
  exact ⟨i,t,ht,by change g i x t ∈ F x; rwa [et],congrArg (f x) et⟩
end EAC.ResultI.Count.HP.Uniform.VectorPivot14
end
