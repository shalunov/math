import SequenceSet1795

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

structure Classes (X : S.{u}) where
  inside : X ∈ V
  repr : ∀ d ∈ X, ∃ f, f ∈ d
  covers : ∀ f ∈ C₀, ∃ d ∈ X, f ∈ d
  val : S.{u} → α
  mem : ∀ d ∈ X, ∀ f, f ∈ d ↔ f ∈ C₀ ∧ val d = q.lim f

theorem classes (c : Frame V m) : ∃ X, Nonempty (Classes p q X) := by
  classical
  obtain ⟨s,hs,r⟩ := c.power q.inside
  obtain ⟨X,hX,t⟩ := separate c hs (IsClass C₀ O U δ Z (N.tick 1))
    (classD p q (var c))
  have existsRep (d) (hd : d ∈ X) : ∃ f ∈ C₀, ∀ g, g ∈ d ↔ g ∈ C₀ ∧ q.lim f = q.lim g := by
    obtain ⟨u,f,hf,h⟩ := (t _).mp hd
    have sub := PSet.subset_iff.mp ((r _ (c.down hX hd)).mp u)
    have k (g) (hg : g ∈ C₀) := (h _ hg).trans (closeIff p (q.tends _ hf) (q.tends _ hg))
    exact ⟨_,hf,fun g => ⟨fun a => ⟨sub a,(k _ (sub a)).mp a⟩,
      fun ⟨v,w⟩ => (k _ v).mpr w⟩⟩
  let val := fun d => if hd : d ∈ X then q.lim (existsRep d hd).choose else 0
  refine ⟨X,⟨⟨hX,?_,?_,val,?_⟩⟩⟩
  · intro d hd
    obtain ⟨f,hf,h⟩ := existsRep d hd
    exact ⟨f,(h _).mpr ⟨hf,rfl⟩⟩
  · intro f hf
    obtain ⟨d,hd,h⟩ := separate c q.inside (Close O U δ Z (N.tick 1) f)
      (closeD p c (con c (c.down q.inside hf)) (var c))
    exact ⟨_,(t _).mpr ⟨(r _ hd).mpr (PSet.subset_iff.mpr fun _ v => ((h _).mp v).1),
      f,hf,fun g hg => (h g).trans (and_iff_right hg)⟩,
      (h _).mpr ⟨hf,(closeIff p (q.tends _ hf) (q.tends _ hf)).mpr rfl⟩⟩
  intro d hd
  unfold val
  rw [dite_eq_left hd]
  exact (existsRep _ hd).choose_spec.2

variable (L : Classes p q X)

theorem faithful (ha : a ∈ X) (hb : b ∈ X) : a.Equiv b ↔ L.val a = L.val b := by
  constructor
  · intro u
    obtain ⟨f,h⟩ := L.repr _ ha
    exact ((L.mem _ ha _).mp h).2.trans
      ((L.mem _ hb _).mp ((PSet.Mem.congr_right u).mp h)).2.symm
  intro eq
  apply PSet.Mem.ext
  intro f
  rw [L.mem _ ha,L.mem _ hb,eq]

end IU1795.Ordinary.Cauchy
end
