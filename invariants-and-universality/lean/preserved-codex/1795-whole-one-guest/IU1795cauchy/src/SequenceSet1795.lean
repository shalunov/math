import TailLimits1795

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Ordinary.Cauchy
open IU1795.Ordinary.Fourth
open IU1795.Ordinary.Transport
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632 IU1794 IU1794.Extension
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary
open IU1795.Ordinary.Normalize IU1795.Ordinary.Weight IU1795.Ordinary.Canonical
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}} {G : Generic M B}
  {κ θ : Cardinal.{u}} {V O K Θ J Y Rl : S.{u}}
  {m : Interpretation G κ θ} {c : Frame V m}
  {A : Type (u+2)} {R : Env B → A → Prop} {x y z : A → S.{u}}
  {H : Hosts V} {C : Coding V O K Rl} {N : Clock O}
variable {W U₀ P₀ A₀ D₀ E₀ I₀ s d a b f v w r t n i g j h bank : S.{u}}
open InvariantsUniversality.Omission
open scoped BigOperators

variable {U P A₁ I δ Z e o Q X : S.{u}} {α : Type (u+2)} [NormedAddCommGroup α]
open Filter Topology

variable (p : Evaluation V N U P e A₁ I Z δ (normAddGroupNorm α))

structure Seqs (C₀ : S.{u}) where
  inside : C₀ ∈ V
  all : ∀ f ∈ V, f ∈ C₀ ↔ ∃ fn : SetFunction O U f, CauchySeq (sample p fn)
  fn : ∀ f ∈ C₀, SetFunction O U f
  lim : S.{u} → α
  tends : ∀ f, ∀ h : f ∈ C₀, Tendsto (sample p (fn _ h)) atTop (𝓝 (lim f))

theorem sequences [CompleteSpace α] (c : Frame V m) :
    ∃ C₀, Nonempty (Seqs p C₀) := by
  classical
  obtain ⟨r,hr,rr⟩ := c.space p.omega p.space
  obtain ⟨s,hs,q⟩ := separate c hr (fun f => Close O U δ Z (N.tick 1) f f)
    (closeD p c (var c) (var c))
  have all (f) (hf : f ∈ V) : f ∈ s ↔ ∃ fn : SetFunction O U f, CauchySeq (sample p fn) := by
    rw [q,rr _ hf]
    exact ⟨fun ⟨fn,h⟩ => ⟨fn,(selfIff p fn).mp h⟩,
      fun ⟨fn,h⟩ => ⟨fn,(selfIff p fn).mpr h⟩⟩
  have read (f) (hf : f ∈ s) := (all _ (c.down hs hf)).mp hf
  have fn (f) (hf : f ∈ s) := (read f hf).choose
  have lim (f) : ∃ x : α, ∀ hf : f ∈ s, Tendsto (sample p (fn f hf)) atTop (𝓝 x) := by
    by_cases h : f ∈ s
    · obtain ⟨l,t⟩ := cauchySeq_tendsto_of_complete (read f h).choose_spec
      exact ⟨l,fun _ => t⟩
    exact ⟨0,fun u => (h u).elim⟩
  choose l d using lim
  exact ⟨_,⟨⟨hs,all,fn,l,d⟩⟩⟩

variable {C₀ : S.{u}} (q : Seqs p C₀)

theorem seqEq (hf : f ∈ C₀) (hg : g ∈ C₀) (u : f.Equiv g) : q.lim f = q.lim g := by
  have eq : sample p (q.fn _ hf) = sample p (q.fn _ hg) := by
    funext i
    exact ofEdge p (q.fn _ hg) (.refl (N.tick i))
      ((PSet.Mem.congr_right u).mp (atEdge N (q.fn _ hf) i).2)
  exact tendsto_nhds_unique (q.tends _ hf) (eq.symm ▸ q.tends _ hg)

def IsClass (C₀ O U δ Z v d : S.{u}) :=
  ∃ f ∈ C₀, ∀ g ∈ C₀, g ∈ d ↔ Close O U δ Z v f g

include q in
theorem classD (d : T c R x) :
    D c R (fun r => IsClass C₀ O U δ Z (N.tick 1) (x r)) :=
  (con c q.inside).some ((con c q.inside).all
    (((var c).mem d.wk.wk).bi (closeD p c (var c).wk (var c))))

end IU1795.Ordinary.Cauchy
end
