import ConstantClasses1795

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

def Point (U A₁ f g i z : S.{u}) :=
  ∃ a ∈ U, pairSet i a ∈ f ∧ ∃ b ∈ U, pairSet i b ∈ g ∧ pairSet (pairSet a b) z ∈ A₁

include p in
theorem pointD {i : A → S.{u}} (a : T c R x) (b : T c R y)
    (l : T c R i) (w : T c R z) :
    D c R (fun r => Point U A₁ (x r) (y r) (i r) (z r)) :=
  (con c p.space).some ((a.wk.edge l.wk (var c)).and
    ((con c p.space).some ((b.wk.wk.edge l.wk.wk (var c)).and
      ((con c p.plus).edge ((var c).wk.pair (var c)) w.wk.wk))))

def SumRep (O U A₁ f g h : S.{u}) :=
  ∀ i ∈ O, ∀ z ∈ U, pairSet i z ∈ h → Point U A₁ f g i z

def SumOn (O U A₁ x y z : S.{u}) :=
  ∃ f ∈ x, ∃ g ∈ y, ∃ h ∈ z, SumRep O U A₁ f g h

include p in
theorem sumD (a : T c R x) (b : T c R y) (w : T c R z) :
    D c R (fun r => SumOn O U A₁ (x r) (y r) (z r)) :=
  a.some (b.wk.some (w.wk.wk.some ((con c p.omega).all ((con c p.space).all
    (((var c).wk.wk.edge (var c).wk (var c)).imp
      (pointD p (var c).wk.wk.wk.wk (var c).wk.wk.wk (var c).wk (var c)))))))

theorem sumRepLimit (hf : f ∈ C₀) (hg : g ∈ C₀) (hn : SetFunction O U h)
    (u : SumRep O U A₁ f g h) :
    Tendsto (sample p hn) atTop (𝓝 (q.lim f + q.lim g)) := by
  have eq : sample p hn = fun i => sample p (q.fn _ hf) i + sample p (q.fn _ hg) i := by
    funext i
    obtain ⟨hz,v⟩ := atEdge N hn i
    obtain ⟨a,_,w,b,_,t,r⟩ := u _ (N.mem i) _ hz v
    rw [← ofEdge p (q.fn _ hf) (.refl _) w,← ofEdge p (q.fn _ hg) (.refl _) t]
    exact p.addition _ _ _ r
  rw [eq]
  exact (q.tends _ hf).add (q.tends _ hg)

theorem sumVal (ha : a ∈ X) (hb : b ∈ X) (hd : d ∈ X) (u : SumOn O U A₁ a b d) :
    L.val d = L.val a + L.val b := by
  obtain ⟨f,hf,g,hg,h,hh,v⟩ := u
  obtain ⟨s,r⟩ := (L.mem _ ha _).mp hf
  obtain ⟨t,w⟩ := (L.mem _ hb _).mp hg
  obtain ⟨l,z⟩ := (L.mem _ hd _).mp hh
  rw [r,w,z]
  exact tendsto_nhds_unique (q.tends _ l) (sumRepLimit p q s t (q.fn _ l) v)

end IU1795.Ordinary.Cauchy
end
