import P223Gap
open IU16410 IU823FO.Machine IU222FO IU223FO
open IU823FO hiding row
noncomputable section
namespace IU223FO.Project
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 4500000
set_option maxRecDepth 6500
variable {Γ : Type u} {A : Ctx M Γ}
variable {I J F G i j k a Y W H r d U E K t v z : M.obj} {n m w b : N M}
open IU221FO IU223FO.Slice
variable {x y z₀ C₀ E₀ : Real M} {S₀ : M.obj}

theorem unary_constants (ad : AD M) (f : isMap M Y) (x : Real M) :
    AE M (fun u => ∀ d, charged Y x d → Lower M d (value Y x u)) := by
  obtain ⟨a,W,_,y,_,v⟩ := one_coordinate f x M.empty
  have k := contains_c ad (finite_countable (single_fin M M.empty)) y a
  unfold ContainsC C at k
  simp only [v] at k
  exact k

theorem unary_escapes (ad : AD M) (f : isMap M Y) (h : DiffuseLaw Y x)
    (g : isMap M W) (y : Real M) :
    AE M (fun u => ¬charged W y (value Y x u)) := by
  obtain ⟨a,B,_,b,_,v⟩ := one_coordinate f x M.empty
  obtain ⟨r,D₀,_,e,_,t⟩ := one_coordinate g y M.empty
  have c := finite_countable (single_fin M M.empty)
  have z : NoAtom M (single M M.empty) a B := by
    intro d
    simp only [v]
    exact h d
  have k := escapes_constants ad c c z e r
  unfold C at k
  simp only [v,t] at k
  exact k

def PairCones (R T : M.obj) (x y u v : Real M) :=
  (∀ d, (Lower M d (value R x u) ∧ Lower M d (value T y v)) ↔
    (charged R x d ∧ charged T y d)) ∧
    ¬Lower M (value R x u) (value T y v) ∧ ¬Lower M (value T y v) (value R x u)

theorem pairConesD (R T : M.obj) (x y : Real M) : Event₂ M (PairCones R T x y) := by
  intro Γ A u v p q
  unfold PairCones value charged Positive row
  repeat' first | with_reducible apply d_lower | cp223step
  all_goals first | exact p.up | exact q.up

theorem own (f : isMap M Y) (x u : Real M) : Lower M (value Y x u) (value Y x u) := by
  obtain ⟨v,t⟩ := f (join x u)
  exact ⟨v,t,v,t,TLe.refl _⟩

/-- For arbitrary diffuse internal degree maps the whole lower intersection
on two independent draws is exactly the intersection of their positive
cones. In particular their observed degrees are incomparable. -/
theorem exact_pair_cones (ad : AD M) (f : isMap M Y) (h : DiffuseLaw Y x)
    (g : isMap M W) (l : DiffuseLaw W y) (c : CountableIn M I)
    (hi : M.mem i I) (hj : M.mem j I) (ne : i ≠ j) :
    Typical M I (fun r => PairCones Y W x y (row M r i) (row M r j)) := by
  have b := independent_cones ad f g c hi hj ne x y
  apply (two_laws ad (pairConesD _ _ _ _) c hi hj ne).mpr
  have w := (two_laws ad (separatesD Y W x y) c hi hj ne).mp b
  apply (w.both ((unary_constants ad f x).both (unary_escapes ad f h g y))).imp
  rintro u ⟨s,p,a⟩
  apply (s.both ((unary_constants ad g y).both (unary_escapes ad g l f x))).imp
  rintro v ⟨z,q,t⟩
  exact ⟨fun d => ⟨fun k => z d k.1 k.2,fun k => ⟨p d k.1,q d k.2⟩⟩,
    fun k => a (z _ (own f x u) k).2,fun k => t (z _ k (own g y v)).1⟩

theorem exact_pair_stripes (ad : AD M) (f : isMap M Y) (h : DiffuseLaw Y x)
    (g : isMap M W) (l : DiffuseLaw W y) (e : m ≠ n) :
    Dyadic.Vanishes (fun z => ¬PairCones Y W x y (stripe z m) (stripe z n)) := by
  have d : Event₂ M (PairCones Y W x y) := pairConesD Y W x y
  rw [independent_stripes ad e d]
  exact (two_independent_reals ad (countable_omega M) m.ok n.ok (fun b => e (N.ext b)) d).mp
    (exact_pair_cones ad f h g l (countable_omega M) m.ok n.ok (fun b => e (N.ext b)))

/-- The same witness both draws satisfy, with no independent draws
silently identified with the complementary records of the decoder. -/
theorem obstruction_samples (ad : AD M) (o : Obstruction x 1 G C₀ E₀) (e : m ≠ n) :
    let R := descend x G E₀
    (¬charged R x (degree x)) ∧
    Dyadic.Vanishes (fun z => ¬PairCones R R x x (stripe z m) (stripe z n)) ∧
    AE M (fun u => ∀ v, GoodAt G E₀ u v →
      ¬charged R x (degree (stripe v 0)) ∧ ¬Cone M x (degree (stripe v 0))) := by
  have y := descent_map x G E₀
  have h := descent_diffuse o
  refine ⟨decode_on_positive o,exact_pair_stripes ad y h y h e,?_⟩
  apply ((unary_escapes ad y h y x).both (descent_avoids o)).imp
  intro z t v b
  rw [← descent_at o b]
  exact t

end IU223FO.Project
