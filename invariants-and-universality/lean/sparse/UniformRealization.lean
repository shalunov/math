module

public import UniformOldDistance

@[expose] public section
open scoped Cardinal
universe u
namespace IU.Root
variable {V : Type u}

theorem through_of_corridor_sequence {H : SimpleGraph V} (p : ℕ → V) (L : ℕ)
    (hs : ∀ k < L, H.Adj (p k) (p (k+1)))
    (hv : ∀ k, 0 < k → k < L → valency H (p k) = 2)
    (hn : ∀ k, k+2 ≤ L → p (k+2) ≠ p k)
    (m k : ℕ) (h : k+m+1 ≤ L) : Through H m (p k) (p (k+1)) (p (k+m+1)) := by
  induction m generalizing k with
  | zero => exact .stop _ _
  | succ m ih =>
    have w := ih (k+1) (by omega : k+1+m+1 ≤ L)
    have he : k+1+m+1 = k+(m+1)+1 := by omega
    rw [he] at w
    exact .step (hv (k+1) (by omega) (by omega))
      (hs k (by omega)) (hs (k+1) (by omega)) (hn k (by omega)) w

namespace UniformSubdivision
open EdgeOrientation
variable {G : SimpleGraph V}

private noncomputable def pointForward (n : ℕ) (e : G.edgeSet) (k : ℕ) : UniformVertex G n :=
  if h : k ≤ n+2 then pointAt n e k h else .inl (left e)

private noncomputable def pointBackward (n : ℕ) (e : G.edgeSet) (k : ℕ) : UniformVertex G n :=
  pointAt n e (n+2-k) (Nat.sub_le _ _)

private theorem pointForward_eq (n : ℕ) (e : G.edgeSet) (k : ℕ) (h : k ≤ n+2) :
    pointForward n e k = pointAt n e k h := by simp [pointForward,h]

private theorem pointAt_mid (n : ℕ) (e : G.edgeSet) (k : ℕ) (h₀ : 0 < k) (hL : k < n+2) :
    valency (graph G n) (pointAt n e k (by omega)) = 2 := by
  let i : Fin (n+1) := ⟨k-1,by omega⟩
  have hi : k = i.val+1 := by dsimp [i]; omega
  have he : pointAt n e k (by omega) = .inr (e,i) := by
    simpa only [← hi] using at_inner n e i
  rw [he]
  exact mid_valency n e i

theorem corridor_forward (n : ℕ) (e : G.edgeSet) :
    ∃ a : (graph G n).neighborSet (.inl (left e)),
      Through (graph G n) (n+1) (.inl (left e)) a.val (.inl (right e)) := by
  let p := pointForward n e
  have hs (k : ℕ) (hk : k < n+2) : (graph G n).Adj (p k) (p (k+1)) := by
    unfold p
    rw [pointForward_eq n e k (by omega),pointForward_eq n e (k+1) (by omega)]
    exact at_step n e k hk
  have hv (k : ℕ) (hk : 0 < k) (hL : k < n+2) : valency (graph G n) (p k) = 2 := by
    unfold p
    rw [pointForward_eq n e k (by omega)]
    exact pointAt_mid n e k hk hL
  have hn (k : ℕ) (hk : k+2 ≤ n+2) : p (k+2) ≠ p k := by
    unfold p
    rw [pointForward_eq n e k (by omega),pointForward_eq n e (k+2) (by omega)]
    intro h
    have hk' := at_inj n e _ _ h
    omega
  have h₀ : p 0 = .inl (left e) := by unfold p; rw [pointForward_eq n e 0 (by omega),at_zero]
  have hL : p (n+2) = .inl (right e) := by unfold p; rw [pointForward_eq n e (n+2) (by omega),at_last]
  have h := through_of_corridor_sequence p (n+2) hs hv hn (n+1) 0 (by omega)
  have he : 0+(n+1)+1 = n+2 := by omega
  rw [he,h₀,hL] at h
  exact ⟨⟨p 1, h₀ ▸ hs 0 (by omega)⟩,h⟩

theorem corridor_backward (n : ℕ) (e : G.edgeSet) :
    ∃ a : (graph G n).neighborSet (.inl (right e)),
      Through (graph G n) (n+1) (.inl (right e)) a.val (.inl (left e)) := by
  let p := pointBackward n e
  have hs (k : ℕ) (hk : k < n+2) : (graph G n).Adj (p k) (p (k+1)) := by
    have he : n+2-k = (n+2-(k+1))+1 := by omega
    unfold p pointBackward
    have h := (at_step n e (n+2-(k+1)) (by omega)).symm
    simpa only [← he] using h
  have hv (k : ℕ) (hk : 0 < k) (hL : k < n+2) : valency (graph G n) (p k) = 2 :=
    pointAt_mid n e (n+2-k) (by omega) (by omega)
  have hn (k : ℕ) (hk : k+2 ≤ n+2) : p (k+2) ≠ p k := by
    intro h
    have hk' := at_inj n e (Nat.sub_le _ _) (Nat.sub_le _ _) h
    omega
  have h₀ : p 0 = .inl (right e) := by simp [p,pointBackward]
  have hL : p (n+2) = .inl (left e) := by simp [p,pointBackward]
  have h := through_of_corridor_sequence p (n+2) hs hv hn (n+1) 0 (by omega)
  have he : 0+(n+1)+1 = n+2 := by omega
  rw [he,h₀,hL] at h
  exact ⟨⟨p 1, h₀ ▸ hs 0 (by omega)⟩,h⟩

noncomputable def realization (G : SimpleGraph V) (n : ℕ) :
    CorridorRealization G (graph G n) (n+1) where
  old := old G n
  valency_old := old_valency n
  edge_trace := by
    intro x y h
    let e := midpoint h
    have he : s(x,y) = s(left e,right e) := represent e
    change ∃ a : (graph G n).neighborSet (.inl x),
      Through (graph G n) (n+1) (.inl x) a.val (.inl y)
    rcases Sym2.eq_iff.mp he with ⟨hx,hy⟩ | ⟨hx,hy⟩
    · rw [hx,hy]; exact corridor_forward n e
    · rw [hx,hy]; exact corridor_backward n e
  edist_iff := edist_iff_adj n

theorem mk_uniformVertex (G : SimpleGraph V) (n : ℕ) (h : ℵ₀ ≤ Cardinal.mk V) :
    Cardinal.mk (UniformVertex G n) = Cardinal.mk V := by
  have hd : Cardinal.mk G.edgeSet ≤ Cardinal.mk V := by
    calc
      Cardinal.mk G.edgeSet ≤ Cardinal.mk (Sym2 V) := Cardinal.mk_subtype_le _
      _ ≤ Cardinal.mk (V × V) := Cardinal.mk_le_of_surjective Sym2.mk_surjective
      _ = Cardinal.mk V := by rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.mul_eq_self h]
  have hf : ((n+1 : ℕ) : Cardinal.{u}) ≤ Cardinal.mk V :=
    (Cardinal.natCast_lt_aleph0 (n := n+1)).le.trans h
  have hmiddle : Cardinal.mk (G.edgeSet × Fin (n+1)) ≤ Cardinal.mk V := by
    rw [Cardinal.mk_prod,Cardinal.lift_uzero,Cardinal.lift_mk_fin]
    exact (mul_le_mul' hd hf).trans_eq (Cardinal.mul_eq_self h)
  rw [Cardinal.mk_sum,Cardinal.lift_id]
  exact le_antisymm (by simpa [Cardinal.add_eq_self h] using add_le_add_right hmiddle (Cardinal.mk V))
    le_self_add

theorem connected (G : SimpleGraph V) (n : ℕ) (hG : G.Connected) : (graph G n).Connected := by
  obtain ⟨x,hx⟩ := G.connected_iff_exists_forall_reachable.mp hG
  refine (graph G n).connected_iff_exists_forall_reachable.mpr ⟨.inl x,?_⟩
  have hx' (y : V) : (graph G n).Reachable (.inl x) (.inl y) := by
    apply SimpleGraph.reachable_of_edist_ne_top
    obtain ⟨p,hp⟩ := (hx y).exists_walk_length_eq_edist
    rw [edist_old,← hp,← Nat.cast_mul]
    exact ENat.natCast_ne_top _
  rintro (y|⟨e,i⟩)
  · exact hx' y
  · have hp : (graph G n).Walk (.inl (left e)) (.inr (e,i)) := by
      simpa only [Nat.zero_add,at_zero,at_inner] using segmentWalk n e 0 (i.val+1) (by omega)
    exact (hx' (left e)).trans hp.reachable

#print axioms realization
#print axioms mk_uniformVertex
#print axioms connected

end UniformSubdivision
end IU.Root
