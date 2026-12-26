import GH.Base
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-! Ordinary forest bands, Appendix A.1.1, lines 129–139.
All chains and distances refer to the original graph. -/

open SimpleGraph
open scoped ENat

namespace IUGHForestBands

variable {X : Type*} {G : SimpleGraph X} {o x y : X} {k r : ℕ}

/-- One ordinary choice per connected component, even for a disconnected forest. -/
noncomputable def root (G : SimpleGraph X) (x : X) : X :=
  (G.connectedComponentMk x).nonempty_supp.some

private theorem root_reach (G : SimpleGraph X) (x : X) : G.Reachable (root G x) x :=
  ConnectedComponent.exact (G.connectedComponentMk x).nonempty_supp.some_mem

private theorem root_eq (h : G.Reachable x y) : root G x = root G y :=
  congrArg (fun C : G.ConnectedComponent => C.nonempty_supp.some)
    (ConnectedComponent.sound h)

/-- The parity of the index of the block of r consecutive depths. -/
noncomputable def color (G : SimpleGraph X) (r : ℕ) (x : X) : Bool :=
  decide (G.dist (root G x) x / r % 2 = 0)

private theorem depth_le (ho : G.Reachable o x) (h : GH.Near G r x y) :
    G.dist o y ≤ G.dist o x + r := by
  have hd : G.dist x y ≤ r := Nat.cast_le.mp ((GH.near_reach h).coe_dist_eq_edist.trans_le h)
  exact (ho.dist_triangle_left y).trans (Nat.add_le_add_left hd _)

private theorem same_band (hr : 1 ≤ r) (hroot : root G x = o) (h : GH.Near G r x y)
    (hc : color G r x = color G r y) :
    G.dist o x / r = G.dist o y / r := by
  have ho : G.Reachable o x := hroot ▸ root_reach G x
  unfold color at hc
  rw [← root_eq (GH.near_reach h), hroot, decide_eq_decide] at hc
  have h₁ := Nat.div_le_div_right (c := r) (depth_le ho h)
  have h₂ := Nat.div_le_div_right (c := r)
    (depth_le (ho.trans (GH.near_reach h)) (GH.near_symm h))
  rw [Nat.add_div_right _ hr] at h₁ h₂
  omega

private theorem unique_geodesic (hG : G.IsAcyclic) {p q : G.Walk o x}
    (hp : p.length = G.dist o x) (hq : q.length = G.dist o x) : p = q :=
  Subtype.mk.inj ((hG.subsingleton_path o x).elim
    ⟨p, p.isPath_of_length_eq_dist hp⟩ ⟨q, q.isPath_of_length_eq_dist hq⟩)

private theorem outward (hG : G.IsAcyclic) {p : G.Walk o x} {q : G.Walk o y}
    (hp : p.length = G.dist o x) (hq : q.length = G.dist o y) (e : G.Adj x y)
    (hd : G.dist o y = G.dist o x + 1) (hk : k ≤ G.dist o x) :
    p.getVert k = q.getVert k := by
  have eq : q = p.concat e := unique_geodesic hG hq (by rw [Walk.length_concat, hp, hd])
  rw [eq, Walk.concat_eq_append, Walk.getVert_append', ite_eq_left (hk.trans_eq hp.symm)]

/-- To go below depth k and return, a walk must spend at least
(dx - k + 1) + (dy - k + 1) steps. Follow one edge at a time. -/
private theorem common_prefix (hG : G.IsAcyclic) (h : GH.Near G r x y)
    {p : G.Walk o x} {q : G.Walk o y}
    (hp : p.length = G.dist o x) (hq : q.length = G.dist o y)
    (hx : k ≤ G.dist o x) (hy : k ≤ G.dist o y)
    (hs : k = 0 ∨ 2 * k + r ≤ G.dist o x + G.dist o y + 1) :
    p.getVert k = q.getVert k := by
  induction r generalizing x with
  | zero =>
    have hxy : x = y := by simpa [GH.Near] using h
    subst x
    rw [unique_geodesic hG hp hq]
  | succ n ih =>
    rcases GH.near_succ.mp h with rfl | ⟨z, e, hz⟩
    · rw [unique_geodesic hG hp hq]
    have hoz := p.reachable.trans e.reachable
    obtain ⟨s, _, hlen⟩ := hoz.exists_path_of_dist
    have hd := hG.dist_eq_dist_add_one_of_adj_of_reachable o e p.reachable
    have hzy := depth_le hoz hz
    have hkz : k ≤ G.dist o z := by omega
    refine Eq.trans (b := s.getVert k) ?_ (ih hz hlen hkz (by omega))
    rcases hd with hd | hd
    · exact (outward hG hlen hp e.symm hd hkz).symm
    · exact outward hG hp hlen e hd hx

/-- A monochromatic chain keeps its root, its band, and all ancestors through
depth d - ⌊r/2⌋, where d is the bottom of that band. -/
theorem chain_prefix (hG : G.IsAcyclic) (hr : 1 ≤ r) {b : Bool}
    (f : GH.F G r {z | color G r z = b} x y)
    (ho : root G x = o) {p : G.Walk o x} (hp : p.length = G.dist o x) :
    root G y = o ∧ G.dist o x / r = G.dist o y / r ∧
    ∃ q : G.Walk o y, q.length = G.dist o y ∧
      ∀ k ≤ G.dist o x / r * r - r / 2, p.getVert k = q.getVert k := by
  induction f with
  | start => exact ⟨ho, rfl, p, hp, fun _ _ => rfl⟩
  | @step w u prev h hu ih =>
    obtain ⟨hw, hb, s, hs, hprefix⟩ := ih
    have hc : color G r w = b := prev.right
    have hwu := same_band hr hw h (hc.trans (Eq.symm hu))
    have hbu := hb.trans hwu
    obtain ⟨q, _, hq⟩ := (s.reachable.trans (GH.near_reach h)).exists_path_of_dist
    refine ⟨(root_eq (GH.near_reach h)).symm.trans hw, hbu, q, hq, ?_⟩
    intro k hk
    have dw := Nat.div_mul_le_self (G.dist o w) r
    have du := Nat.div_mul_le_self (G.dist o u) r
    rw [← hb] at dw
    rw [← hbu] at du
    exact (hprefix k hk).trans (common_prefix hG h hs hq (by omega) (by omega) (by omega))

private theorem band_bound (hG : G.IsAcyclic) (hr : 1 ≤ r) (b : Bool)
    (t : ℕ) (ht : r / 2 ≤ t) :
    GH.Bound G r {z | color G r z = b} ((r + t) + (r + t)) := by
  intro x y f
  obtain ⟨p, _, hp⟩ := (root_reach G x).exists_path_of_dist
  obtain ⟨_, hb, q, hq, hprefix⟩ := chain_prefix hG hr f rfl hp
  let d := G.dist (root G x) x / r * r
  have hx : G.dist (root G x) x < d + r := Nat.lt_div_mul_add hr
  have hy : G.dist (root G x) y < d + r := by
    unfold d
    rw [hb]
    exact Nat.lt_div_mul_add hr
  have he : p.getVert (d - t) = q.getVert (d - t) :=
    hprefix _ (Nat.sub_le_sub_left ht d)
  have h₁ : GH.Near G (r + t) (p.getVert (d - t)) x :=
    (p.drop (d - t)).edist_le.trans (Nat.cast_le.mpr (by rw [Walk.drop_length, hp]; omega))
  have h₂ : GH.Near G (r + t) (q.getVert (d - t)) y :=
    (q.drop (d - t)).edist_le.trans (Nat.cast_le.mpr (by rw [Walk.drop_length, hq]; omega))
  rw [he] at h₁
  exact GH.near_add (GH.near_symm h₁) h₂

/-- The printed cutoff is d - r (truncated subtraction). -/
theorem forest_bands (G : SimpleGraph X) (hG : G.IsAcyclic) (r : ℕ) (hr : 1 ≤ r) :
    ∃ c : X → Bool, ∀ b, GH.Bound G r {x | c x = b} (4 * r) := by
  refine ⟨color G r, fun b => ?_⟩
  rw [show 4 * r = r + r + (r + r) by omega]
  exact band_bound hG hr b r (by omega)

/-- At the printed scale, the entire same-colour part of the closed ball
belongs to the centre's component. Any two members of that component are
within 4r in the ambient extended distance. -/
theorem forest_components (G : SimpleGraph X) (hG : G.IsAcyclic) (r : ℕ) (hr : 1 ≤ r) :
    ∃ c : X → Bool, ∀ x,
      (∀ y, G.edist x y ≤ (r : ℕ∞) → c y = c x → GH.F G r {z | c z = c x} x y) ∧
      (∀ y z, GH.F G r {u | c u = c x} x y → GH.F G r {u | c u = c x} x z →
        G.edist y z ≤ ((4 * r : ℕ) : ℕ∞)) := by
  obtain ⟨c, hc⟩ := forest_bands G hG r hr
  exact ⟨c, fun x => ⟨fun _ h hy => .step (.start rfl) h hy,
    fun _ _ hy hz => hc (c x) (hy.symm.trans hz)⟩⟩

/-- Thicken each component by half the chain scale. Distinct thickenings
of the same colour cannot overlap. Leave uncovered points as singletons. -/
private def partition (G : SimpleGraph X) (r : ℕ) (S : Set X) : Setoid X where
  r x y := x = y ∨ ∃ v w, GH.Near G (r / 2) x v ∧ GH.F G r S v w ∧ GH.Near G (r / 2) w y
  iseqv := by
    refine ⟨fun _ => .inl rfl, ?_, ?_⟩
    · rintro x y (rfl | ⟨v, w, hv, f, hw⟩)
      · exact .inl rfl
      · exact .inr ⟨w, v, GH.near_symm hw, f.symm, GH.near_symm hv⟩
    · rintro x y z (rfl | ⟨v, w, hv, f, hw⟩) h
      · exact h
      rcases h with rfl | ⟨a, b, ha, g, hb⟩
      · exact .inr ⟨v, w, hv, f, hw⟩
      have e : GH.Near G r w a := GH.near_mono (GH.near_add hw ha) (by omega)
      exact .inr ⟨v, b, hv, (f.step e g.left).trans g, hb⟩

/-- Two partitions of the whole vertex set. At chain scale r the capture
radius is ⌊r/2⌋ and the ambient bound for every cell is 4r. -/
theorem forest_partitions (G : SimpleGraph X) (hG : G.IsAcyclic) (r : ℕ) (hr : 1 ≤ r) :
    ∃ P : Bool → Setoid X,
      (∀ b x y, (P b).r x y → G.edist x y ≤ ((4 * r : ℕ) : ℕ∞)) ∧
      (∀ x, ∃ b, ∀ y, G.edist x y ≤ ((r / 2 : ℕ) : ℕ∞) → (P b).r x y) := by
  refine ⟨fun b => partition G r {z | color G r z = b}, ?_, ?_⟩
  · intro b x y h
    rcases h with rfl | ⟨v, w, hv, f, hw⟩
    · exact GH.near_self G (4 * r) _
    have hmid := band_bound hG hr b (r / 2) le_rfl f
    exact GH.near_mono (GH.near_add (GH.near_add hv hmid) hw) (by omega)
  · intro x
    exact ⟨color G r x, fun _ h => .inr ⟨x, x, GH.near_self _ _ _, .start rfl, h⟩⟩

/-- Equivalently, specify the radius of the full closed balls first. -/
theorem forest_all_balls (G : SimpleGraph X) (hG : G.IsAcyclic) (r : ℕ) (hr : 1 ≤ r) :
    ∃ P : Bool → Setoid X,
      (∀ b x y, (P b).r x y → G.edist x y ≤ ((8 * r : ℕ) : ℕ∞)) ∧
      (∀ x, ∃ b, ∀ y, G.edist x y ≤ (r : ℕ∞) → (P b).r x y) := by
  have h := forest_partitions G hG (2 * r) (by omega)
  rw [show 4 * (2 * r) = 8 * r by omega, show 2 * r / 2 = r by omega] at h
  exact h

end IUGHForestBands
