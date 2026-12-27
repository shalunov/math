import BoxFormula1795

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Ordinary.Scalar
open IU1795.Ordinary.Size
open IU1795.Ordinary.Cauchy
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

variable {U P A₁ I δ Z e o Q X : S.{u}}

variable {S₀ F₀ R₀ T₀ Z₀ δ₀ : S.{u}}

variable (L : Line V N X) {F : ℝ → ℝ → ℝ}
def Binary (O X R₀ t d : S.{u}) :=
  ∃ a ∈ X, ∃ b ∈ X, t.Equiv (pairSet a b) ∧ ∀ i ∈ O, i ∈ d ↔ Holds O R₀ a b i

def Op (P g : S.{u}) (F : ℝ → ℝ → ℝ) :=
  g ∈ V ∧ SetFunction P X g ∧
    ∀ a b d, pairSet (pairSet a b) d ∈ g → L.val d = F (L.val a) (L.val b)

theorem binary (c : Frame V m) (hp : P ∈ V) (sq : squareSet X P)
    (codes : Boxes V N F R₀) (cont : Continuous (fun z : ℝ × ℝ => F z.1 z.2)) :
    ∃ g, Op L P g F := by
  have rel : Relation c (Binary O X R₀) := fun a d =>
    (con c L.inside).some ((con c L.inside).some ((a.wk.wk.eq ((var c).wk.pair (var c))).and
      ((con c L.omega).all (((var c).mem d.wk.wk.wk).bi
        (holdsD L.omega codes.1 (var c).wk.wk (var c).wk (var c))))))
  have det (a) (ha : a ∈ X) (b) (hb : b ∈ X) (t) (u : t.Equiv (pairSet a b))
      (d) (hd : d ∈ X) (s : Binary O X R₀ t d) : L.val d = F (L.val a) (L.val b) := by
    obtain ⟨x,hx,y,hy,e,r⟩ := s
    obtain ⟨l,v⟩ := groundPair_inj (u.symm.trans e)
    rw [(L.eq ha hx).mp l,(L.eq hb hy).mp v]
    exact (L.reads _ hd).unique ⟨(L.reads _ hd).1,fun i => (r _ (ratIn N i)).trans
      (holdsIff codes (L.reads _ hx) (L.reads _ hy) cont.continuousAt i)⟩
  have maps : MapsTo P X (Binary O X R₀) := by
    intro t ht
    obtain ⟨a,ha,b,hb,u⟩ := (sq _).mp ht
    obtain ⟨d,hd,_,r⟩ := closeAt c L codes ha hb cont.continuousAt
    exact ⟨⟨_,hd,_,ha,_,hb,u,r⟩,fun _ x _ y l v =>
      (L.eq x y).mpr ((det _ ha _ hb _ u _ x l).trans (det _ ha _ hb _ u _ y v).symm)⟩
  obtain ⟨g,hg,fn,h⟩ := rel.graph hp L.inside maps
  refine ⟨_,hg,fn,fun a b d e => ?_⟩
  obtain ⟨u,v⟩ := typed fn e
  obtain ⟨ha,hb⟩ := (prodPair sq).mp u
  exact det _ ha _ hb _ (.refl _) _ v ((h _ u _ v).mp e)

theorem rational (q : RationalOrder V N Q) (c : Frame V m) (r : ℚ) :
    ∃ x ∈ X, L.val x = r := by
  obtain ⟨a,ha,h⟩ := separate c L.omega (fun x => pairSet x (rat N r) ∈ Q)
    ((con c q.graph).edge (var c) (con c (c.down L.omega (ratIn N r))))
  have u : Lower N a r :=
    ⟨fun _ z => ((h _).mp z).1,fun i => (h _).trans ((and_iff_right (ratIn N i)).trans
      ((q.read _ _ _ _ (.refl _) (.refl _)).trans Rat.cast_lt.symm))⟩
  have v := (L.all _ ha).mpr ⟨_,u⟩
  exact ⟨_,v,(L.reads _ v).unique u⟩

end IU1795.Ordinary.Scalar
end
