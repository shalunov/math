import SINRefinement1795

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Ordinary.Normalize
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632 IU1794 IU1794.Extension
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}} {G : Generic M B}
  {κ θ : Cardinal.{u}} {V O K Rl J L W Y : S.{u}}
  {m : Interpretation G κ θ} {c : Frame V m}
  {A : Type (u+2)} {R : Env B → A → Prop} {x y z : A → S.{u}}
variable {h a b i j s t v w U P Q : S.{u}} {d : Row.{u}} {H : Hosts V}

variable {N : Clock O} {δ Z : S.{u}}

/-- (n,k) codes n/2^k for n positive. A finite nonnegative real is
its rounded strict upper cut on the positive dyadics. -/
def rad (N : Clock O) (n k : ℕ) := pairSet (N.tick n) (N.tick k)

structure Cut (N : Clock O) (r : S.{u}) : Prop where
  shape : ∀ a ∈ r, ∃ n k, 0 < n ∧ a.Equiv (rad N n k)
  finite : ∃ a, a ∈ r
  upper : ∀ n k l j, 0 < l → n * 2^j ≤ l * 2^k → rad N n k ∈ r → rad N l j ∈ r
  rounded : ∀ n k, rad N n k ∈ r → ∃ l j, 0 < l ∧ l * 2^k < n * 2^j ∧ rad N l j ∈ r

def below (δ Z x y q : S.{u}) :=
  ∃ r ∈ Z, pairSet (pairSet x y) r ∈ δ ∧ q ∈ r

/-- The metric is an internal function, with a bound Z for its values.
The triangle law is tested on all strict dyadic upper bounds.
The last two laws say exactly that the balls are a base. -/
structure Compatible (V : S.{u}) (N : Clock O) (d : Row.{u}) (δ Z : S.{u}) : Prop where
  distance : δ ∈ V
  values : Z ∈ V
  fn : ∃ p ∈ V, squareSet d.X p ∧ SetFunction p Z δ
  cuts : ∀ x y r, pairSet (pairSet x y) r ∈ δ → Cut N r
  zero : ∀ x ∈ d.X, ∀ y ∈ d.X, x.Equiv y ↔
    ∀ n k, 0 < n → below δ Z x y (rad N n k)
  symm : ∀ x y r, pairSet (pairSet x y) r ∈ δ → pairSet (pairSet y x) r ∈ δ
  triangle : ∀ x y z n k l j, 0 < n → 0 < l →
    below δ Z x y (rad N n k) → below δ Z y z (rad N l j) →
    below δ Z x z (rad N (n * 2^j + l * 2^k) (k+j))
  balls : ∀ x ∈ d.X, ∀ n k, 0 < n → ∃ U ∈ d.opens,
    ∀ y, y ∈ U ↔ y ∈ d.X ∧ below δ Z x y (rad N n k)
  localBase : ∀ U ∈ d.opens, ∀ x ∈ U, ∃ n k, 0 < n ∧
    ∀ y ∈ d.X, below δ Z x y (rad N n k) → y ∈ U

def radii (N : Clock O) (i q : S.{u}) := q.Equiv (pairSet (N.tick 1) i)

theorem makeRadii (c : Frame V m) (ho : O ∈ V) (N : Clock O) :
    ∃ D ∈ V, squareSet O D ∧ ∃ f ∈ V, Graph O D f (radii N) := by
  obtain ⟨D,hD,sq⟩ := c.prod ho ho
  have dr : Relation c (radii N) := fun x y => y.eq ((con c (c.down ho (N.mem 1))).pair x)
  refine ⟨_,hD,sq,dr.graph ho hD (fun i hi => ?_)⟩
  exact ⟨⟨_,(prodPair sq).mpr ⟨N.mem 1,hi⟩,.refl _⟩,fun _ _ _ _ a b => a.trans b.symm⟩

/-- Look up the radius in the graph before testing the old indexed open. -/
def fits (d : Row.{u}) (δ Z D f i b : S.{u}) :=
  ∃ q ∈ D, pairSet i q ∈ f ∧ ∃ U ∈ d.opens, pairSet b U ∈ d.base ∧ d.e ∈ U ∧
    ∀ x ∈ U, below δ Z d.e x q

theorem fitsD (c : Frame V m) (g : d.Laws V K) (u : Compatible V N d δ Z)
    {D f : S.{u}} (hd : D ∈ V) (hf : f ∈ V) : Relation c (fits d δ Z D f) := by
  have he := c.down g.carrier g.unit
  intro A R x y a b
  exact (con c hd).some (((con c hf).edge a.wk (var c)).and
    ((con c g.topology).some (((con c g.basis).edge b.wk.wk (var c)).and
      (((con c he).mem (var c)).and ((var c).all ((con c u.values).some
        (((con c u.distance).edge ((con c he).pair (var c).wk) (var c)).and
          ((var c).wk.wk.wk.mem (var c)))))))))

theorem fitsTotal (g : d.Laws V K) (u : Compatible V N d δ Z) {D f : S.{u}}
    (r : Graph O D f (radii N)) (i : S.{u}) (hi : i ∈ O) :
    ∃ b ∈ K, fits d δ Z D f i b := by
  obtain ⟨k,e⟩ := N.enum i hi
  obtain ⟨q,hq,edge⟩ := (r.1.2 i hi).1
  have eq : q.Equiv (rad N 1 k) :=
    ((r.2 i hi q hq).mp edge).trans (pairSet_congr (.refl _) e)
  obtain ⟨_,o,s⟩ := u.balls _ g.unit 1 k Nat.one_pos
  have t := (s _).mpr ⟨g.unit,(u.zero _ g.unit _ g.unit).mp (.refl _) _ k Nat.one_pos⟩
  obtain ⟨b,hb,_,w,z,j,a⟩ := g.globalBase _ o _ t
  refine ⟨b,g.bounded _ hb,q,hq,edge,_,w,z,j,fun x hx => ?_⟩
  obtain ⟨_,v,hv,hr,l⟩ := (s _).mp (a _ hx)
  exact ⟨v,hv,hr,(PSet.Mem.congr_left eq).mpr l⟩

end IU1795.Ordinary.Normalize
end
