import PullbackMiss1795

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Ordinary.Transport
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632 IU1794 IU1794.Extension
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary
open IU1795.Ordinary.Normalize IU1795.Ordinary.Weight IU1795.Ordinary.Canonical
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}} {G : Generic M B}
  {κ θ : Cardinal.{u}} {V O K Θ J L Y Rl : S.{u}}
  {m : Interpretation G κ θ} {c : Frame V m}
  {A : Type (u+2)} {R : Env B → A → Prop} {x y z : A → S.{u}}
  {H : Hosts V} {C : Coding V O K Rl} {N : Clock O}

variable {I : Type u} [Nontrivial I] {X : I → Type u} {v : View M X κ}

def realView (v : View M X κ) (R : S.{u}) : View M X κ := {v with reals := R}

theorem changeReals (d : DomainsIn V θ v) (e : Rl.Equiv v.reals) :
    DomainsIn V θ (realView v Rl) := by
  have h := d.exact
  have w := @PSet.Mem.congr_right _ _ e
  refine ⟨⟨h.positions,h.axes,h.points,h.faces,h.arguments,?_,?_,h.labelSet,h.families,h.lists,
    ?_,?_⟩,d.positions,d.distinct,d.sites,d.faces,d.args,d.rules,d.outputs,d.assignments,d.catalogue⟩
  · simpa only [FullFunctions,SetFunction,realView,w] using h.decoderSet
  · simpa only [FullFunctions,SetFunction,realView,w] using h.tableSet
  · simpa only [View.Arrays,View.Families,View.Row,View.Runs,View.AtPoint,realView,w] using h.upper
  · simpa only [View.Arrays,View.Families,View.Row,View.Runs,View.AtPoint,realView,w] using h.lower

variable {P : Type u} [Preorder P] {e : Presentation P B} {F : FilterOn M P}

theorem realEq (c : Frame V m) (l : Link e F m) (same : V.Equiv (extension F))
    (code : ResultCode M V κ Rl) : Rl.Equiv (eval e F (Cantor B)) := by
  have h := (PSet.Mem.congr_right same).mpr (l.toChart.eval_in l.code m.real)
  have subsets : FullSubsets V (segment M ℵ₀) (eval e F (Cantor B)) := by
    obtain ⟨_,_,hp⟩ := m.model.reals
    intro x hx
    have u := (PSet.Mem.congr_right same).mp hx
    rw [PSet.Mem.congr_right (l.toChart.evaluated m.real)]
    simpa only [PSet.subset_iff,PSet.Mem.congr_right (l.oldOrd m.count)] using
      collapse_power m.model.founded m.model.ext hp x ((PSet.Mem.congr_right l.same).mp u)
  apply PSet.Mem.ext
  intro x
  constructor
  · intro hx
    have y := c.down code.reals hx
    exact (subsets _ y).mpr ((code.full _ y).mp hx)
  intro hx
  have y := c.down h hx
  exact (code.full _ y).mpr ((subsets _ y).mp hx)

def SharedAxes (M : Hull.{u}) (V : S.{u}) (κ θ : Cardinal.{u}) :=
  ∀ Rl, ResultCode M V κ Rl → ∀ k : ℕ, 2 ≤ k →
    ∃ (I : Type u) (_ : Fintype I) (_ : Nontrivial I) (X : I → Type u)
      (v : View M X κ), Fintype.card I = k ∧ Ground X κ θ ∧ v.reals = Rl ∧
        DomainsIn V θ v ∧ Slots V M X

theorem sharedAxes (c : Frame V m) (l : Link e F m) (same : V.Equiv (extension F))
    (ev : Evaluation e F κ θ) (all : ∀ k, 2 ≤ k → Enriched e F κ θ k) :
    SharedAxes M V κ θ := by
  intro Rl code k hk
  obtain ⟨I,hi,nt,X,he,hx,refl₀,⟨G',d⟩,a,s,t⟩ := all k hk
  have dom := domainsIn same ev d refl₀ a
  exact ⟨I,hi,nt,X,realView (view e F X κ) Rl,he,hx.ground,rfl,
    changeReals dom (realEq c l same code),slots l same d s t⟩

end IU1795.Ordinary.Transport
end
