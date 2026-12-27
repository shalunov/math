import ClassAddition1795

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

theorem negVal (c : Frame V m) (ha : a ∈ X) :
    ∃ d ∈ X, L.val d = -L.val a := by
  obtain ⟨f,h⟩ := L.repr _ ha
  obtain ⟨hf,eq⟩ := (L.mem _ ha _).mp h
  have fn := q.fn _ hf
  obtain ⟨g,hg,gn,comp⟩ := chain c p.omega p.space p.space (c.down q.inside hf) fn p.minus p.neg
  have point : sample p gn = fun i => -sample p fn i := by
    funext i
    obtain ⟨hx,u⟩ := atEdge N fn i
    obtain ⟨y,_,v⟩ := (p.neg.2 _ hx).1
    exact (ofEdge p gn (.refl _) (comp _ _ _ u v)).symm.trans (p.inverse _ _ v)
  have t : Tendsto (sample p gn) atTop (𝓝 (-L.val a)) := by
    rw [point,eq]
    exact (q.tends _ hf).neg
  obtain ⟨d,hd,_,v⟩ := realize p q L hg gn t
  exact ⟨_,hd,v⟩

theorem inversion (c : Frame V m) (sq : squareSet X P₀) (ha : A₀ ∈ V)
    (fn : SetFunction P₀ X A₀)
    (read : ∀ a b d, pairSet (pairSet a b) d ∈ A₀ → L.val d = L.val a + L.val b)
    (he : E₀ ∈ X) (zero : L.val E₀ = 0) :
    ∃ I₀ ∈ V, SetFunction X X I₀ ∧ ∀ a d, pairSet a d ∈ I₀ → L.val d = -L.val a := by
  let r := fun a d => pairSet (pairSet a d) E₀ ∈ A₀
  have rel : Relation c r := fun a d =>
    (con c ha).edge (a.pair d) (con c (c.down L.inside he))
  have det (a d) (h : r a d) : L.val d = -L.val a :=
    eq_neg_of_add_eq_zero_right ((read _ _ _ h).symm.trans zero)
  have maps : MapsTo X X r := by
    intro a h
    obtain ⟨d,hd,inv⟩ := negVal p q L c h
    obtain ⟨z,hz,u⟩ := (fn.2 _ ((prodPair sq).mpr ⟨h,hd⟩)).1
    have e := (faithful p q L hz he).mpr (by rw [read _ _ _ u,inv,add_neg_cancel,zero])
    exact ⟨⟨_,hd,(PSet.Mem.congr_left (pairSet_congr (.refl _) e)).mp u⟩,
      fun _ hl _ hr l t => (faithful p q L hl hr).mpr ((det _ _ l).trans (det _ _ t).symm)⟩
  obtain ⟨I,hI,f,h⟩ := rel.graph L.inside L.inside maps
  exact ⟨_,hI,f,fun _ _ u => det _ _ ((h _ (typed f u).1 _ (typed f u).2).mp u)⟩

end IU1795.Ordinary.Cauchy
end
