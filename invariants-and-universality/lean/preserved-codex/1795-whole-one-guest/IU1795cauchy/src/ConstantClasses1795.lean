import SequenceClasses1795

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
variable {C₀ : S.{u}} (q : Seqs p C₀)
variable (L : Classes p q X)

theorem realize (hf : f ∈ V) (fn : SetFunction O U f) {l : α}
    (t : Tendsto (sample p fn) atTop (𝓝 l)) : ∃ a ∈ X, f ∈ a ∧ L.val a = l := by
  have u := (q.all _ hf).mpr ⟨fn,t.cauchySeq⟩
  obtain ⟨a,ha,g⟩ := L.covers _ u
  exact ⟨_,ha,g,((L.mem _ ha _).mp g).2.trans (tendsto_nhds_unique (q.tends _ u) t)⟩

def Const (O a d : S.{u}) := ∃ f ∈ d, ∀ i ∈ O, pairSet i a ∈ f

include p in
theorem constD (c : Frame V m) : Relation c (Const O) := fun x d =>
  d.some ((con c p.omega).all ((var c).wk.edge (var c) x.wk.wk))

theorem constVal (_ha : a ∈ U) (hd : d ∈ X) (u : Const O a d) : L.val d = p.val a := by
  obtain ⟨f,hf,h⟩ := u
  obtain ⟨v,w⟩ := (L.mem _ hd _).mp hf
  have t := q.tends _ v
  have eq : sample p (q.fn _ v) = fun _ => p.val a :=
    funext fun i => (ofEdge p (q.fn _ v) (.refl _) (h _ (N.mem i))).symm
  rw [eq] at t
  exact w.trans (tendsto_nhds_unique t tendsto_const_nhds)

theorem constants (c : Frame V m) : ∃ E ∈ V, SetFunction U X E ∧
    ∀ a d, pairSet a d ∈ E → L.val d = p.val a := by
  have maps : MapsTo U X (Const O) := by
    intro a ha
    constructor
    · have rel : Relation c (fun _ z => z.Equiv a) :=
        fun _ z => z.eq (con c (c.down p.space ha))
      obtain ⟨f,hf,fn,u⟩ := rel.graph p.omega p.space (fun _ _ =>
        ⟨⟨_,ha,.refl _⟩,fun _ _ _ _ l r => l.trans r.symm⟩)
      have h (i) (hi : i ∈ O) := (u _ hi _ ha).mpr (.refl _)
      have t : sample p fn = fun _ => p.val a :=
        funext fun i => (ofEdge p fn (.refl _) (h _ (N.mem i))).symm
      obtain ⟨d,hd,v,_⟩ := realize p q L hf fn (l := p.val a) (by rw [t]; exact tendsto_const_nhds)
      exact ⟨_,hd,_,v,h⟩
    intro x hx y hy u v
    exact (faithful p q L hx hy).mpr ((constVal p q L ha hx u).trans (constVal p q L ha hy v).symm)
  obtain ⟨E,hE,fn,h⟩ := Relation.graph (constD p c) p.space L.inside maps
  refine ⟨_,hE,fn,fun a d e => ?_⟩
  obtain ⟨ha,hd⟩ := typed fn e
  exact constVal p q L ha hd ((h _ ha _ hd).mp e)

end IU1795.Ordinary.Cauchy
end
