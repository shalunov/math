import KoebeWork.Koebe
import KoebeWork.RegularBase
import IU17141.FiniteHost

/-! Straight segments in a disk packing. A segment between two tangent
centers is covered by the corresponding closed disks and is strictly
outside every third disk. This rules out crossings and overlaps. -/

namespace PlanarHost
noncomputable section
open SimpleGraph unitInterval
universe u
variable {V : Type u} {G : SimpleGraph V}

def sqDist (z w : ℂ) : ℝ := (z.re-w.re)^2 + (z.im-w.im)^2

/-- No finiteness is required for the noncrossing argument. -/
structure DiskSegments (G : SimpleGraph V) where
  p : V → ℂ
  r : V → ℝ
  pos : ∀ i, 0 < r i
  sep : ∀ i j, i ≠ j → (r i+r j)^2 ≤ sqDist (p i) (p j)
  touch : ∀ i j, G.Adj i j → sqDist (p i) (p j) = (r i+r j)^2

namespace DiskSegments
variable (D : DiskSegments G)

def arc (d : G.Dart) (t : I) := D.p d.fst + (t.val : ℂ) * (D.p d.snd - D.p d.fst)

theorem inj : Function.Injective D.p := by
  intro i j he
  by_contra hn
  have h := D.sep i j hn
  have hp := add_pos (D.pos i) (D.pos j)
  rw [he,sqDist,sub_self,sub_self] at h
  norm_num at h
  exact hp.ne' h

theorem start (d : G.Dart) : D.arc d 0 = D.p d.fst := by simp [arc]
theorem finish (d : G.Dart) : D.arc d 1 = D.p d.snd := by simp [arc]
theorem rev (d : G.Dart) (t : I) : D.arc d.symm t = D.arc d (σ t) := by
  change D.p d.snd + (t.val : ℂ) * (D.p d.fst - D.p d.snd) = _
  rw [arc,coe_symm_eq,Complex.ofReal_sub,Complex.ofReal_one]
  ring

theorem simple (d : G.Dart) : Function.Injective (D.arc d) := by
  intro s t h
  rw [arc,arc,add_right_inj] at h
  have hn := sub_ne_zero.mpr (D.inj.ne d.snd_ne_fst)
  exact Subtype.ext (Complex.ofReal_injective (mul_right_cancel₀ hn h))

private theorem quad (d : G.Dart) (t : I) (w : ℂ) :
    sqDist (D.arc d t) w =
      (1-t.val) * sqDist (D.p d.fst) w + t.val * sqDist (D.p d.snd) w -
        (1-t.val)*t.val * sqDist (D.p d.fst) (D.p d.snd) := by
  simp only [sqDist,arc,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im]
  ring

private theorem radius_ineq {A B C : ℝ} (ha : 0 < A) (hb : 0 < B) (hc : 0 < C) (t : I) :
    C^2 < (1-t.val)*(A+C)^2 + t.val*(B+C)^2 - (1-t.val)*t.val*(A+B)^2 := by
  have hw : 0 < (1-t.val)*A+t.val*B := by
    rcases t.property.1.eq_or_lt with e|h
    · simpa only [← e,sub_zero,one_mul,zero_mul,add_zero] using ha
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr t.property.2) ha.le)
        (mul_pos h hb)
  apply sub_pos.mp
  have hid : (1-t.val)*(A+C)^2 + t.val*(B+C)^2 - (1-t.val)*t.val*(A+B)^2 - C^2 =
      2*C*((1-t.val)*A+t.val*B) + ((1-t.val)*A-t.val*B)^2 := by ring
  rw [hid]
  exact add_pos_of_pos_of_nonneg (by positivity) (sq_nonneg _)

/-- The full segment misses every unrelated closed disk, even if that
disk touches both endpoint disks. -/
theorem outside (d : G.Dart) (t : I) (v : V) (ha : v ≠ d.fst) (hb : v ≠ d.snd) :
    (D.r v)^2 < sqDist (D.arc d t) (D.p v) := by
  rw [quad,D.touch _ _ d.adj]
  exact (radius_ineq (D.pos d.fst) (D.pos d.snd) (D.pos v) t).trans_le
    (sub_le_sub_right (add_le_add
      (mul_le_mul_of_nonneg_left (D.sep _ _ ha.symm) (sub_nonneg.mpr t.property.2))
      (mul_le_mul_of_nonneg_left (D.sep _ _ hb.symm) t.property.1)) _)

private theorem start_sq (d : G.Dart) (t : I) :
    sqDist (D.arc d t) (D.p d.fst) = (t.val*(D.r d.fst+D.r d.snd))^2 := by
  have h := D.touch _ _ d.adj
  rw [mul_pow,← h]
  simp only [sqDist,arc,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im]
  ring

theorem covered (d : G.Dart) (t : I) :
    sqDist (D.arc d t) (D.p d.fst) ≤ (D.r d.fst)^2 ∨
    sqDist (D.arc d t) (D.p d.snd) ≤ (D.r d.snd)^2 := by
  by_cases h : t.val*(D.r d.fst+D.r d.snd) ≤ D.r d.fst
  · left
    rw [start_sq]
    exact pow_le_pow_left₀
      (mul_nonneg t.property.1 (add_pos (D.pos _) (D.pos _)).le) h 2
  · right
    have ht := D.start_sq d.symm (σ t)
    rw [D.rev,symm_symm] at ht
    change sqDist (D.arc d t) (D.p d.symm.fst) ≤ (D.r d.snd)^2
    rw [ht]
    apply pow_le_pow_left₀ (mul_nonneg (σ t).property.1 (add_pos (D.pos _) (D.pos _)).le)
    change (1-t.val)*(D.r d.snd+D.r d.fst) ≤ D.r d.snd
    linarith

private theorem avoid_other (d : G.Dart) (t : I) (v : V)
    (ha : v ≠ d.fst) (hb : v ≠ d.snd) : D.arc d t ≠ D.p v := by
  intro h
  have h' := D.outside d t v ha hb
  rw [h,sqDist,sub_self,sub_self] at h'
  linarith [sq_nonneg (D.r v)]

private theorem avoid (d : G.Dart) (v : V) (t : I) (h : D.arc d t = D.p v) :
    t = 0 ∨ t = 1 := by
  by_cases ha : v = d.fst
  · exact .inl (D.simple d (h.trans (ha.symm ▸ (D.start d).symm)))
  by_cases hb : v = d.snd
  · exact .inr (D.simple d (h.trans (hb.symm ▸ (D.finish d).symm)))
  exact False.elim (D.avoid_other d t v ha hb h)

/-- On two rays with a common origin, a noninitial intersection would
put one of the other endpoints on the longer segment. -/
private theorem ordered {d e : G.Dart} {s t : I}
    (hne : d.edge ≠ e.edge) (h : D.arc d s = D.arc e t)
    (ha : d.fst = e.fst) (hst : s ≤ t) (ht : t ≠ 0) : False := by
  have hne' : e.snd ≠ d.snd := by
    intro hb
    exact hne (congrArg Dart.edge (Dart.ext _ _ (Prod.ext ha hb.symm)))
  let α : I := ⟨s.val/t.val,div_mem s.property.1 t.property.1 hst⟩
  apply D.avoid_other d α e.snd (ha ▸ e.snd_ne_fst) hne'
  rw [arc,arc,ha,add_right_inj] at h
  rw [arc,ha]
  have nz : (t.val : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (coe_ne_zero.mpr ht)
  apply (mul_left_cancel₀ nz)
  rw [mul_add,← mul_assoc,show (α.val : ℂ) = (s.val : ℂ)/t.val from Complex.ofReal_div _ _,
    mul_div_cancel₀ _ nz,h]
  ring

private theorem common {d e : G.Dart} {s t : I}
    (hne : d.edge ≠ e.edge) (h : D.arc d s = D.arc e t)
    (ha : d.fst = e.fst) : s = 0 := by
  by_contra hs
  rcases le_total s t with hst|hts
  · have ht : t ≠ 0 := fun h0 => hs (le_antisymm (h0 ▸ hst) s.property.1)
    exact D.ordered hne h ha hst ht
  · exact D.ordered hne.symm h.symm ha.symm hts hs

theorem apart (d e : G.Dart) (s t : I) (hne : d.edge ≠ e.edge)
    (h : D.arc d s = D.arc e t) : s = 0 ∨ s = 1 := by
  have hd : D.arc d.symm (σ s) = D.arc e t := by rwa [rev,symm_symm]
  have he : D.arc d s = D.arc e.symm (σ t) := by rwa [rev,symm_symm]
  by_cases h₁ : e.fst = d.fst
  · exact Or.inl (D.common hne h h₁.symm)
  by_cases h₂ : e.fst = d.snd
  · exact Or.inr (symm_eq_zero.mp (D.common (by simpa using hne) hd h₂.symm))
  by_cases h₃ : e.snd = d.fst
  · exact Or.inl (D.common (by simpa using hne) he h₃.symm)
  by_cases h₄ : e.snd = d.snd
  · have hb : D.arc d.symm (σ s) = D.arc e.symm (σ t) := by rwa [rev,symm_symm]
    exact Or.inr (symm_eq_zero.mp (D.common (by simpa using hne) hb h₄.symm))
  have hcov := D.covered e t
  rw [← h] at hcov
  exact False.elim (hcov.elim (D.outside _ _ _ h₁ h₂).not_ge (D.outside _ _ _ h₃ h₄).not_ge)

/-- The segment construction gives a genuine planar drawing. -/
def drawing : Drawing G where
  p := D.p
  inj := D.inj
  γ := D.arc
  cont := by intro d; unfold arc; fun_prop
  simple := D.simple
  start := D.start
  finish := D.finish
  rev := D.rev
  avoid := D.avoid
  apart := D.apart

end DiskSegments

/-- For a bounded connected guest, retain the adjacent-radius comparison
from the finite packing step of the host construction. -/
theorem Planar.straightPacking [Finite V] {Δ : ℕ} (hp : Planar G)
    (hg : Bounded G Δ) (hc : G.Connected) :
    ∃ D : DiskSegments G, ∀ i j, G.Adj i j →
      D.r i ≤ ringConstant (max (3*Δ) 6) * D.r j := by
  obtain ⟨x,y,r,hr,hs,he,hb⟩ := finitePacking koebe hp hg hc
  exact ⟨⟨fun i => ⟨x i,y i⟩,r,hr,hs,he⟩,hb⟩

/-- Contact equivalence on the original vertices, including nonedges. -/
private theorem connected_contact [Finite V] (hp : Planar G) (hc : G.Connected) :
    ∃ D : DiskSegments G, ∀ i j, G.Adj i j ↔
      sqDist (D.p i) (D.p j) = (D.r i + D.r j)^2 := by
  by_cases h : 3 ≤ Nat.card V
  · obtain ⟨F,hf⟩ := hp G ⟨Function.Embedding.refl _, fun _ _ h => h⟩ hc h
    have : Finite G.Dart := Finite.of_injective _ Dart.toProd_injective
    obtain ⟨x,y,r,hr,hs,he,_⟩ := koebe (sphereExtension F hc hf)
    let p : V → ℂ := fun i => ⟨x (.inl i),y (.inl i)⟩
    let R : V → ℝ := fun i => r (.inl i)
    have eq (i j) : G.Adj i j ↔ sqDist (p i) (p j) = (R i + R j)^2 :=
      (triangulateAdj F i j).symm.trans (he _ _)
    exact ⟨⟨p,R,fun i => hr _,fun i j hij => hs _ _ (fun e => hij (Sum.inl.inj e)),
      fun i j => (eq i j).mp⟩,eq⟩
  · classical
    let := Fintype.ofFinite V
    have hg : Bounded G (Fintype.card V) := fun i =>
      ⟨Finset.univ.filter (G.Adj i),fun _ => by simp,Finset.card_le_univ _⟩
    obtain ⟨D,_⟩ := hp.straightPacking hg hc
    refine ⟨D,fun i j => ⟨D.touch i j,?_⟩⟩
    intro he
    have hn : i ≠ j := by
      rintro rfl
      rw [sqDist,sub_self,sub_self] at he
      linarith [sq_pos_of_pos (add_pos (D.pos i) (D.pos i))]
    obtain ⟨k,hk⟩ := mem_support_of_reachable hn (hc i j)
    by_cases e : k = j
    · exact e ▸ hk
    · have hh : 2 < (Finset.univ : Finset V).card := Finset.two_lt_card_iff.mpr
        ⟨i,k,j,Finset.mem_univ _,Finset.mem_univ _,Finset.mem_univ _,hk.ne,hn,e⟩
      rw [Finset.card_univ,← Nat.card_eq_fintype_card] at hh
      exact False.elim (h hh)

private theorem spaced {p : V → ℂ} {r : V → ℝ} (hr : ∀ i, 0 < r i)
    (idx : V → ℕ) (M : ℝ) (hm : ∀ i, |(p i).re| + r i ≤ M)
    {i j : V} (hne : idx i ≠ idx j) :
    (r i+r j)^2 < sqDist
      ⟨(p i).re+(idx i : ℝ)*(2*|M|+1),(p i).im⟩
      ⟨(p j).re+(idx j : ℝ)*(2*|M|+1),(p j).im⟩ := by
  let X (v : V) := (p v).re+(idx v : ℝ)*(2*|M|+1)
  have bound (v w : V) (h : idx v < idx w) : r v + r w < X w - X v := by
    have hd : (idx v : ℝ)+1 ≤ idx w := by exact_mod_cast h
    have hu := mul_le_mul_of_nonneg_right hd
      (show 0 ≤ 2*|M|+1 by positivity)
    unfold X
    linarith [hm v,hm w,le_abs_self (p v).re,neg_le_abs (p w).re,le_abs_self M]
  have ha : r i+r j < |X i-X j| := by
    rcases lt_or_gt_of_ne hne with h|h
    · rw [abs_sub_comm]
      exact (bound i j h).trans_le (le_abs_self _)
    · rw [add_comm]
      exact (bound j i h).trans_le (le_abs_self _)
  have hs := (sq_lt_sq₀ (add_pos (hr _) (hr _)).le (abs_nonneg _)).mpr ha
  rw [sq_abs] at hs
  exact hs.trans_le (le_add_of_nonneg_right (sq_nonneg _))

/-- Translate the finitely many component packings far enough apart that
there are no contacts between components. Includes the empty graph. -/
theorem Planar.contactPacking [Finite V] (hp : Planar G) :
    ∃ D : DiskSegments G, ∀ i j, G.Adj i j ↔
      sqDist (D.p i) (D.p j) = (D.r i + D.r j)^2 := by
  have packed (c : G.ConnectedComponent) :
      ∃ D : DiskSegments (G.induce c.supp), ∀ i j, (G.induce c.supp).Adj i j ↔
        sqDist (D.p i) (D.p j) = (D.r i + D.r j)^2 :=
    connected_contact (hp.induce _) c.connected_toSimpleGraph
  choose D ht using packed
  let C := G.connectedComponentMk
  have surj : Function.Surjective C := fun c => c.nonempty_supp
  have : Finite G.ConnectedComponent := Finite.of_surjective C surj
  let := Fintype.ofFinite G.ConnectedComponent
  let idx (i : V) := (Fintype.equivFin G.ConnectedComponent (C i)).val
  have eq (i j) : idx i = idx j ↔ C i = C j := by
    unfold idx
    rw [← Fin.ext_iff, Equiv.apply_eq_iff_eq]
  let p (i : V) := (D (C i)).p ⟨i,rfl⟩
  let r (i : V) := (D (C i)).r ⟨i,rfl⟩
  have hr (i : V) : 0 < r i := (D (C i)).pos _
  have read (i : V) (c) (h : C i = c) :
      p i = (D c).p ⟨i,h⟩ ∧ r i = (D c).r ⟨i,h⟩ := by subst c; exact ⟨rfl,rfl⟩
  obtain ⟨M,hM⟩ := (Set.finite_range (fun i : V => |(p i).re| + r i)).bddAbove
  have hm (i : V) : |(p i).re| + r i ≤ M := hM (Set.mem_range_self i)
  let z (i : V) : ℂ := ⟨(p i).re+(idx i : ℝ)*(2*|M|+1),(p i).im⟩
  have same (i j : V) (h : C i = C j) : sqDist (z i) (z j) = sqDist (p i) (p j) := by
    simp only [z,sqDist,(eq i j).mpr h,add_sub_add_right_eq_sub]
  have sep (i j : V) (ne : i ≠ j) : (r i+r j)^2 ≤ sqDist (z i) (z j) := by
    by_cases h : C i = C j
    · rw [same i j h,(read i _ h).1,(read i _ h).2,(read j _ rfl).1,(read j _ rfl).2]
      exact (D (C j)).sep _ _ (fun e => ne (congrArg Subtype.val e))
    · exact (spaced hr idx M hm (mt (eq i j).mp h)).le
  have touch (i j : V) : G.Adj i j ↔ sqDist (z i) (z j) = (r i+r j)^2 := by
    by_cases h : C i = C j
    · rw [same i j h,(read i _ h).1,(read i _ h).2,(read j _ rfl).1,(read j _ rfl).2]
      exact ht (C j) ⟨i,h⟩ ⟨j,rfl⟩
    · exact ⟨fun he => False.elim (h (ConnectedComponent.connectedComponentMk_eq_of_adj he)),
        fun he => False.elim ((spaced hr idx M hm (mt (eq i j).mp h)).ne' he)⟩
  exact ⟨⟨z,r,hr,sep,fun i j => (touch i j).mp⟩,touch⟩

/-- Every finite graph satisfying the combinatorial predicate admits a
noncrossing straight-segment drawing of its original vertices. -/
theorem Planar.straightDrawing [Finite V] (hp : Planar G) :
    ∃ D : Drawing G, ∀ d t, D.γ d t = D.p d.fst + ((t.val : ℝ) : ℂ) * (D.p d.snd - D.p d.fst) := by
  obtain ⟨D,_⟩ := hp.contactPacking
  exact ⟨D.drawing,fun _ _ => rfl⟩

theorem Planar.drawing [Finite V] (hp : Planar G) : Nonempty (Drawing G) :=
  ⟨hp.straightDrawing.choose⟩

end
end PlanarHost
