import RadiusOrder1795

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

def Near (U δ Z f g i j q : S.{u}) :=
  ∃ a ∈ U, pairSet i a ∈ f ∧ ∃ b ∈ U, pairSet j b ∈ g ∧ below δ Z a b q

def Tail (O U δ Z f g q : S.{u}) :=
  ∃ t ∈ O, ∀ i ∈ O, t ∈ i → ∀ j ∈ O, t ∈ j → Near U δ Z f g i j q

def Close (O U δ Z v f g : S.{u}) :=
  ∀ k ∈ O, Tail O U δ Z f g (pairSet v k)

variable (p : Evaluation V N U P e A₁ I Z δ (normAddGroupNorm α))
include p in
theorem nearD {i j : A → S.{u}} (a : T c R x) (b : T c R y)
    (s : T c R i) (t : T c R j) (q : T c R z) :
    D c R (fun r => Near U δ Z (x r) (y r) (i r) (j r) (z r)) :=
  (con c p.space).some ((a.wk.edge s.wk (var c)).and ((con c p.space).some
    ((b.wk.wk.edge t.wk.wk (var c)).and (belowD p.distance p.values (var c).wk (var c) q.wk.wk))))

include p in
theorem tailD (a : T c R x) (b : T c R y) (q : T c R z) :
    D c R (fun r => Tail O U δ Z (x r) (y r) (z r)) :=
  (con c p.omega).some ((con c p.omega).all (((var c).wk.mem (var c)).imp
    ((con c p.omega).all (((var c).wk.wk.mem (var c)).imp
      (nearD p a.wk.wk.wk b.wk.wk.wk (var c).wk (var c) q.wk.wk.wk)))))

include p in
theorem closeD (c : Frame V m) : Relation c (Close O U δ Z (N.tick 1)) :=
  fun a b => (con c p.omega).all (tailD p a.wk b.wk
    ((con c (c.down p.omega (N.mem 1))).pair (var c)))

def atN (N : Clock O) (fn : SetFunction O U f) (i : ℕ) :=
  (fn.2 _ (N.mem i)).1.choose

theorem atEdge (N : Clock O) (fn : SetFunction O U f) (i : ℕ) :
    atN N fn i ∈ U ∧ pairSet (N.tick i) (atN N fn i) ∈ f :=
  (fn.2 _ (N.mem i)).1.choose_spec

def sample (fn : SetFunction O U f) (i : ℕ) := p.val (atN N fn i)

theorem ofEdge (fn : SetFunction O U f) {l : ℕ} (eq : i.Equiv (N.tick l))
    (u : pairSet i a ∈ f) : p.val a = sample p fn l :=
  (p.same _ (typed fn u).2 _ (atEdge N fn l).1).mp
    (unique fn ((shift eq).mp u) (atEdge N fn l).2)

theorem nearIff (fn : SetFunction O U f) (gn : SetFunction O U g)
    {l m a b : ℕ} (ei : i.Equiv (N.tick l)) (ej : j.Equiv (N.tick m))
    (eq : r.Equiv (rad N a b)) :
    Near U δ Z f g i j r ↔ dist (sample p fn l) (sample p gn m) < dyad a b := by
  rw [dist_eq_norm]
  constructor
  · rintro ⟨x,hx,u,y,hy,v,d,hd,w,h⟩
    rw [← ofEdge p fn ei u, ← ofEdge p gn ej v]
    exact (readsBelow p hx hy a b).mp ⟨_,hd,w,(PSet.Mem.congr_left eq).mp h⟩
  intro h
  obtain ⟨hx,u⟩ := atEdge N fn l
  obtain ⟨hy,v⟩ := atEdge N gn m
  obtain ⟨d,hd,w,z⟩ := (readsBelow p hx hy a b).mpr h
  exact ⟨_,hx,(shift ei).mpr u,_,hy,(shift ej).mpr v,_,hd,w,(PSet.Mem.congr_left eq).mpr z⟩

end IU1795.Ordinary.Cauchy
end
