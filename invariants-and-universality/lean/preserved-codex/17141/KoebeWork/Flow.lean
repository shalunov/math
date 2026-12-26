import KoebeWork.Rotation
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-! Euler's identity from exactness of real circulations.
Test functions assign a value to each vertex and each undirected edge.
Their differences on incident pairs have rank V+E−1. Face differences
give exactly the annihilator and have rank F−1. The ambient dimension
is the number of darts, 2E. -/

namespace PlanarHost
noncomputable section
open SimpleGraph Equiv Finset Matrix Module
open scoped Classical
universe u
variable {V : Type u} {G : SimpleGraph V}
namespace Rotation

private theorem one_kernel {X Y : Type u} [Nonempty X] [AddCommGroup Y] [Module ℝ Y]
    (L : (X → ℝ) →ₗ[ℝ] Y) (hc : L (fun _ => 1) = 0)
    (h : ∀ p, L p = 0 → ∀ x y, p x = p y) : finrank ℝ L.ker = 1 := by
  obtain ⟨x⟩ := ‹Nonempty X›
  have eq : L.ker = ℝ ∙ (fun _ : X => (1 : ℝ)) := by
    ext p
    rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
    constructor
    · intro hp
      refine ⟨p x, ?_⟩
      funext y
      simpa using h p hp x y
    · rintro ⟨r,rfl⟩
      rw [map_smul,hc,smul_zero]
  rw [eq]
  exact finrank_span_singleton fun he => one_ne_zero (congrFun he x)

private def und (d : G.Dart) : G.edgeSet := ⟨d.edge, d.edge_mem⟩

private theorem reverse (d : G.Dart) : und d.symm = und d := Subtype.ext d.edge_symm

private def test (G : SimpleGraph V) : (V ⊕ G.edgeSet → ℝ) →ₗ[ℝ] (G.Dart → ℝ) where
  toFun p d := p (.inl d.fst) - p (.inr (und d))
  map_add' := by
    intro p q
    funext d
    simp only [Pi.add_apply, add_sub_add_comm]
  map_smul' := by
    intro r p
    funext d
    simp [mul_sub]

private theorem test_kernel (hc : G.Connected) : finrank ℝ (test G).ker = 1 := by
  have : Nonempty V := hc.nonempty
  apply one_kernel
  · funext d
    exact sub_self _
  intro p hp
  have eq (d : G.Dart) : p (.inl d.fst) = p (.inr (und d)) :=
    sub_eq_zero.mp (congrFun hp d)
  have adj (d : G.Dart) : p (.inl d.fst) = p (.inl d.snd) := by
    have h := eq d.symm
    rw [reverse] at h
    exact (eq d).trans h.symm
  have con (x y : V) : p (.inl x) = p (.inl y) := by
    have reach := (reachable_iff_reflTransGen _ _).mp (hc x y)
    induction reach with
    | refl => rfl
    | tail _ hxy ih => exact ih.trans (adj ⟨(_, _),hxy⟩)
  obtain ⟨x⟩ := hc.nonempty
  have point (z : V ⊕ G.edgeSet) : p z = p (.inl x) := by
    rcases z with y|⟨e,he⟩
    · exact con y x
    · induction e using Sym2.inductionOn with
      | _ y z => exact (eq ⟨(y,z),he⟩).symm.trans (con y x)
  exact fun y z => (point y).trans (point z).symm

variable (R : Perm G.Dart)

private def orb (d : G.Dart) : Orbits (around R) := Quotient.mk _ d

private theorem orb_next (d : G.Dart) : orb R (R d.symm) = orb R d :=
  Quotient.sound (show (around R).SameCycle (around R d) d from
    Perm.sameCycle_apply_left.mpr Perm.SameCycle.rfl)

private def grad : (Orbits (around R) → ℝ) →ₗ[ℝ] (G.Dart → ℝ) where
  toFun p d := p (orb R d) - p (orb R d.symm)
  map_add' := by
    intro p q
    funext d
    simp only [Pi.add_apply, add_sub_add_comm]
  map_smul' := by
    intro r p
    funext d
    simp [mul_sub]

variable [Fintype V] [DecidableRel G.Adj] [DecidableEq V]

private def faceDiff : (Orbits (around R) → ℝ) →ₗ[ℝ] Dual ℝ (G.Dart → ℝ) :=
  (dotProductEquiv ℝ G.Dart).toLinearMap.comp (grad R)

private theorem face_kernel (F : FaceSystem G)
    (hnext : ∀ f i, F.order ⟨f,faceSucc i⟩ = R (F.order ⟨f,i⟩).symm)
    (hd : DualConnected F) (d₀ : G.Dart) : finrank ℝ (faceDiff R).ker = 1 := by
  have : Nonempty (Orbits (around R)) := ⟨orb R d₀⟩
  apply one_kernel
  · have h : grad R (fun _ => 1) = 0 := funext fun _ => sub_self _
    change dotProductEquiv ℝ G.Dart (grad R _) = 0
    rw [h,map_zero]
  intro p hp x y
  have hz : grad R p = 0 := (dotProductEquiv ℝ G.Dart).injective (hp.trans (map_zero _).symm)
  have rev (d : G.Dart) : p (orb R d) = p (orb R d.symm) := sub_eq_zero.mp (congrFun hz d)
  obtain ⟨d,rfl⟩ := Quotient.mk_surjective x
  obtain ⟨e,rfl⟩ := Quotient.mk_surjective y
  exact (hd (fun z => p (orb R z) = p (orb R e)) (fun z => by rw [rev z])
    (fun i j => by rw [hnext, orb_next]) d e).mpr rfl

/-- Both parts of the pairing telescope, one by rotation at the vertex,
the other by dart reversal. -/
private theorem cancel (hfst : ∀ d, (R d).fst = d.fst) (p : Orbits (around R) → ℝ)
    (q : V ⊕ G.edgeSet → ℝ) : faceDiff R p (test G q) = 0 := by
  let z (d : G.Dart) := p (orb R d)
  let x (d : G.Dart) := q (.inl d.fst)
  let y (d : G.Dart) := q (.inr (und d))
  have hx : (∑ d, z d * x d) = ∑ d, z d.symm * x d := by
    rw [← Equiv.sum_comp R (fun d => z d * x d)]
    apply sum_congr rfl
    intro d _
    have h := orb_next R d.symm
    rw [Dart.symm_symm] at h
    simp only [z,x,h,hfst]
  have hy : (∑ d, z d * y d) = ∑ d, z d.symm * y d := by
    rw [← Equiv.sum_comp (Dart.symm_involutive (G := G)).toPerm (fun d => z d * y d)]
    apply sum_congr rfl
    intro d _
    change z d.symm * q (.inr (und d.symm)) = _
    rw [reverse]
  change (∑ d, (z d - z d.symm) * (x d - y d)) = 0
  simp only [mul_sub, sub_mul, sum_sub_distrib, hx, hy, sub_self]

private theorem pairing {h : G.Dart → ℝ}
    (ha : dotProductEquiv ℝ G.Dart h ∈ (test G).range.dualAnnihilator)
    (q : V ⊕ G.edgeSet → ℝ) :
    (∑ d, h d * (q (.inl d.fst) - q (.inr (und d)))) = 0 :=
  (Submodule.mem_dualAnnihilator _).mp ha _ (LinearMap.mem_range_self _ q)

private theorem pair_skew {h : G.Dart → ℝ}
    (ha : dotProductEquiv ℝ G.Dart h ∈ (test G).range.dualAnnihilator)
    (d : G.Dart) : h d.symm = -h d := by
  let q : V ⊕ G.edgeSet → ℝ := Sum.elim (fun _ => 0) (fun e => if e = und d then -1 else 0)
  have hk : (univ.filter fun e : G.Dart => und e = und d) = {d,d.symm} := by
    ext e
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, und,
      Subtype.mk.injEq, dart_edge_eq_iff]
  have hz := pairing ha q
  have hz' : (∑ e : G.Dart, if und e = und d then h e else 0) = 0 := by
    refine Eq.trans (sum_congr rfl ?_) hz
    intro e _
    by_cases he : und e = und d <;> simp [q,he]
  rw [← sum_filter,hk,sum_pair d.symm_ne.symm,add_comm] at hz'
  exact eq_neg_of_add_eq_zero_left hz'

private theorem pair_balance {h : G.Dart → ℝ}
    (ha : dotProductEquiv ℝ G.Dart h ∈ (test G).range.dualAnnihilator)
    (v : V) : (∑ d : G.Dart, if d.fst = v then h d else 0) = 0 := by
  let q : V ⊕ G.edgeSet → ℝ := Sum.elim (fun x => if x = v then 1 else 0) (fun _ => 0)
  refine Eq.trans (sum_congr rfl ?_) (pairing ha q)
  intro e _
  by_cases he : e.fst = v <;> simp [q,he]

private theorem range_eq (hfst : ∀ d, (R d).fst = d.fst)
    (flow : ∀ h : G.Dart → ℝ, (∀ d, h d.symm = -h d) →
      (∀ v, ∑ d : G.Dart, (if d.fst = v then h d else 0) = 0) →
      ∃ F : G.Dart → ℝ, (∀ d, F (R d.symm) = F d) ∧ ∀ d, F d - F d.symm = h d) :
    (faceDiff R).range = (test G).range.dualAnnihilator := by
  ext φ
  constructor
  · rintro ⟨p,rfl⟩
    rw [Submodule.mem_dualAnnihilator]
    rintro _ ⟨q,rfl⟩
    exact cancel R hfst p q
  · obtain ⟨h,rfl⟩ := (dotProductEquiv ℝ G.Dart).surjective φ
    intro ha
    obtain ⟨F,hF,dh⟩ := flow h (pair_skew ha) (pair_balance ha)
    have along (d e : G.Dart) (hde : (around R).SameCycle d e) : F d = F e := by
      obtain ⟨n,rfl⟩ := hde.exists_nat_pow_eq
      clear hde
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ',Perm.mul_apply,around_apply,hF]
        exact ih
    let p : Orbits (around R) → ℝ := Quotient.lift F along
    have hg : grad R p = h := funext dh
    exact ⟨p,congrArg (dotProductEquiv ℝ G.Dart) hg⟩

private theorem euler (hc : G.Connected) (hfst : ∀ d, (R d).fst = d.fst)
    (F : FaceSystem G) (hf : F.count = Nat.card (Orbits (around R)))
    (hnext : ∀ f i, F.order ⟨f,faceSucc i⟩ = R (F.order ⟨f,i⟩).symm)
    (hd : DualConnected F)
    (flow : ∀ h : G.Dart → ℝ, (∀ d, h d.symm = -h d) →
      (∀ v, ∑ d : G.Dart, (if d.fst = v then h d else 0) = 0) →
      ∃ F : G.Dart → ℝ, (∀ d, F (R d.symm) = F d) ∧ ∀ d, F d - F d.symm = h d) :
    Nat.card V + F.count = Nat.card G.edgeSet + 2 := by
  let := Fintype.ofFinite (Orbits (around R))
  let i : Fin F.count := ⟨0, F.nonempty⟩
  let d := F.order ⟨i,⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 3) (F.ge i)⟩⟩
  have ht := (test G).finrank_range_add_finrank_ker
  rw [test_kernel hc,finrank_pi,Fintype.card_sum] at ht
  have hh := (faceDiff R).finrank_range_add_finrank_ker
  rw [face_kernel R F hnext hd d,finrank_pi,range_eq R hfst flow] at hh
  have hdim := Subspace.finrank_add_finrank_dualAnnihilator_eq (test G).range
  rw [finrank_pi, G.dart_card_eq_twice_card_edges, ← card_edgeSet] at hdim
  rw [hf,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  omega

end Rotation

/-- A rotation system on a connected simple graph with at least three
vertices gives a plane map if each real circulation is a face boundary. -/
theorem flowPlane [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (hc : G.Connected) (hn : 3 ≤ Nat.card V) (R : Perm G.Dart)
    (hfst : ∀ d, (R d).fst = d.fst) (hstar : ∀ d e, d.fst = e.fst → R.SameCycle d e)
    (flow : ∀ h : G.Dart → ℝ, (∀ d, h d.symm = -h d) →
      (∀ v, ∑ d : G.Dart, (if d.fst = v then h d else 0) = 0) →
      ∃ F : G.Dart → ℝ, (∀ d, F (R d.symm) = F d) ∧ ∀ d, F d - F d.symm = h d) :
    ∃ F : FaceSystem G, PlaneMap F := by
  obtain ⟨F,hf,hnext,hd⟩ := Rotation.faces_count hc hn R hfst hstar
  exact ⟨F,hd,Rotation.euler R hc hfst F hf hnext hd flow⟩

end
end PlanarHost
