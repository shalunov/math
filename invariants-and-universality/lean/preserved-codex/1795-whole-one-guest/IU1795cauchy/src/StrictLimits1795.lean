import ClassInverse1795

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

def Within (O U δ Z Q x r : S.{u}) :=
  ∃ a ∈ X, ∃ b ∈ X, x.Equiv (pairSet a b) ∧ ∃ f ∈ a, ∃ g ∈ b,
    ∃ s ∈ V, pairSet s r ∈ Q ∧ Tail O U δ Z f g s

include L in
theorem withinD (c : Frame V m) (hq : OrderCode V N Q) :
    Relation c (Within (X := X) (V := V) O U δ Z Q) :=
  fun x r => (con c L.inside).some ((con c L.inside).some
    ((x.wk.wk.eq ((var c).wk.pair (var c))).and ((var c).wk.some ((var c).wk.some
      (D.existsV (((con c hq.1).edge (var c) r.wk.wk.wk.wk.wk).and
        (tailD p (var c).wk.wk (var c).wk (var c))))))))

theorem withinIff (c : Frame V m) (hq : OrderCode V N Q) (ha : a ∈ X) (hb : b ∈ X)
    (u : t.Equiv (pairSet a b)) (n k : ℕ) :
    Within (X := X) (V := V) O U δ Z Q t (rad N n k) ↔ dist (L.val a) (L.val b) < dyad n k := by
  constructor
  · rintro ⟨x,hx,y,hy,w,f,hf,g,hg,s,_,edge,tail⟩
    obtain ⟨l,r⟩ := groundPair_inj (u.symm.trans w)
    obtain ⟨i,j,n',k',_,lt,eq⟩ := (hq.2 _).mp edge
    obtain ⟨e₁,e₂⟩ := groundPair_inj eq
    obtain ⟨rfl,rfl⟩ := radEq e₂
    obtain ⟨v,e₃⟩ := (L.mem _ hx _).mp hf
    obtain ⟨z,e₄⟩ := (L.mem _ hy _).mp hg
    rw [(faithful p q L ha hx).mp l,(faithful p q L hb hy).mp r,e₃,e₄]
    exact (tailLe p (q.tends _ v) (q.tends _ z) e₁ tail).trans_lt lt
  intro h
  obtain ⟨i,j,hi,lo,up⟩ := dyadBetween dist_nonneg h
  obtain ⟨f,hf⟩ := L.repr _ ha
  obtain ⟨g,hg⟩ := L.repr _ hb
  obtain ⟨v,e₁⟩ := (L.mem _ ha _).mp hf
  obtain ⟨w,e₂⟩ := (L.mem _ hb _).mp hg
  rw [e₁,e₂] at lo
  exact ⟨_,ha,_,hb,u,_,hf,_,hg,_,c.pair (c.down p.omega (N.mem i)) (c.down p.omega (N.mem j)),
    (hq.2 _).mpr ⟨i,j,n,k,hi,up,.refl _⟩,tailOf p (q.tends _ v) (q.tends _ w)
      (a := i) (b := j) (.refl _) lo⟩

end IU1795.Ordinary.Cauchy
end
