import P223Projection
import S223Tape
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

/-- Freeze a countable lower cone and discard the zero-probability sections.
The tested event can be a further conditional probability. -/
theorem freeze_cone (ad : AD M) (c : CountableIn M I) (hd : ∃ z : Real M, degree z = d)
    (P : Real M → M.obj → Prop)
    (e : ∀ g, D (base M).up (fun t =>
      P (view M (read M g t.1)) t.2 → Positive M I (P (view M (read M g t.1))))) :
    Typical M I (fun t => ∀ u, Cone M u d → P u t → Positive M I (P u)) := by
  apply cone_all ad c hd (fun u t => P u t → Positive M I (P u)) e
  intro u _
  by_cases h : Positive M I (P u)
  · exact typical_all (fun _ _ _ => h)
  exact (not_not.mp (mt pos_iff.mpr h)).imp (fun _ _ v a => (v a).elim)

/-- The positive lower cone of the degree graph R at base x. -/
def charged (R : M.obj) (x : Real M) (d : M.obj) :=
  Positive M (single M M.empty) (fun t =>
    Lower M d (read M R (degree (join x (row M t M.empty)))))

def value (R : M.obj) (x v : Real M) := read M R (degree (join x v))
def isMap (M : Model.{u}) (R : M.obj) :=
  ∀ z : Real M, ∃ w : Real M, degree w = read M R (degree z)

theorem charge_cone (R : M.obj) (x u : Real M) :
    charged R x (degree u) ↔ ¬AE M (fun z => ¬Cone M u (value R x z)) := by
  unfold charged value AE
  simp only [lower_degree]
  exact pos_iff

theorem freeze_value (ad : AD M) (hd : ∃ z : Real M, degree z = d)
    (R : M.obj) (x : Real M) :
    AE M (fun v => ∀ e, Lower M e d → Lower M e (value R x v) → charged R x e) := by
  have h := freeze_cone ad (finite_countable (single_fin M M.empty)) hd
    (fun u t => Cone M u (value R x (row M t M.empty)))
    (by intro g; unfold Positive value row; cp223)
  apply AE.imp (P:=fun v => ∀ u, Cone M u d → Cone M u (value R x v) →
    Positive M (single M M.empty) (fun t => Cone M u (value R x (row M t M.empty)))) h
  rintro v p _ ⟨u,rfl,a⟩ b
  exact (charge_cone _ _ _).mpr (pos_iff.mp (p _ a ((lower_degree _ _).mp b)))

theorem two_laws (ad : AD M) {P : Real M → Real M → Prop} (e : Event₂ M P)
    (c : CountableIn M I) (hi : M.mem i I) (hj : M.mem j I) (ne : i ≠ j) :
    Typical M I (fun r => P (row M r i) (row M r j)) ↔ AE M (fun u => AE M (P u)) := by
  rw [two_independent_reals ad c hi hj ne e,ae_at i]
  exact typical_congr (fun _ _ => (ae_at j _).symm)

def Separates (R T : M.obj) (x y u v : Real M) :=
  ∀ d, Lower M d (value R x u) → Lower M d (value T y v) →
    charged R x d ∧ charged T y d

theorem separatesD (R T : M.obj) (x y : Real M) : Event₂ M (Separates R T x y) := by
  intro Γ A u v a b
  unfold Separates Lower charged value Positive row
  cp223
  · exact a.up.up
  exact b.up.up

theorem independent_cones (ad : AD M) (s : isMap M Y) (t : isMap M W)
    (c : CountableIn M I) (hi : M.mem i I) (hj : M.mem j I) (ne : i ≠ j)
    (x y : Real M) :
    Typical M I (fun r => Separates Y W x y (row M r i) (row M r j)) := by
  have e : Event₂ M (fun u v => ∀ d, Lower M d (value Y x u) →
      Lower M d (value W y v) → charged W y d) := by
    intro Γ A u v p q
    unfold Lower value charged Positive row; cp223
    · exact p.up.up
    exact q.up.up
  have f : Event₂ M (fun v u => ∀ d, Lower M d (value W y v) →
      Lower M d (value Y x u) → charged Y x d) := by
    intro Γ A u v p q
    unfold Lower value charged Positive row; cp223
    · exact p.up.up
    exact q.up.up
  have l := (two_laws ad e c hi hj ne).mpr
    (ae_all fun u => freeze_value ad (s (join x u)) W y)
  have r := (two_laws ad f c hj hi ne.symm).mpr
    (ae_all fun v => freeze_value ad (t (join y v)) Y x)
  exact (typical_pair l r).imp fun _ _ h d a b => ⟨h.2 d b a,h.1 d a b⟩
end IU223FO.Project
