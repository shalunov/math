import IU17141.Faces
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-! The combinatorial enlargement in planar-bounded-hosts.tex, lines 29–48.
The graph is specified independently of the topological realization of the faces. -/

namespace PlanarHost
universe u

variable {V : Type u} {G : SimpleGraph V}

/-- A polygon and its alternating-ear triangulation. Cutting off the ear at 0
introduces the chord (1,m-1), then cutting off m-1 introduces (1,m-2), etc.
All diagonals have endpoint sum m or m-1. Duplicate edges and loops are excluded. -/
def zig {m : ℕ} (i j : Fin m) : Prop :=
  i ≠ j ∧ (faceSucc i = j ∨ faceSucc j = i ∨ i.val + j.val = m ∨ i.val + j.val + 1 = m)

theorem zig_symm {m : ℕ} {i j : Fin m} (h : zig i j) : zig j i := by
  unfold zig at *
  rw [add_comm j.val]
  exact ⟨h.1.symm, by rcases h.2 with e|e|e <;> simp [e]⟩

def freshAdj (F : FaceSystem G) (d e : G.Dart) : Prop :=
  ∃ f i j, d = F.order ⟨f,i⟩ ∧ e = F.order ⟨f,j⟩ ∧ zig i j

def triAdj (F : FaceSystem G) : V ⊕ G.Dart → V ⊕ G.Dart → Prop
  | .inl v, .inl w => G.Adj v w
  | .inl v, .inr d | .inr d, .inl v => v = d.fst ∨ v = d.snd
  | .inr d, .inr e => freshAdj F d e

def triangulate (F : FaceSystem G) : SimpleGraph (V ⊕ G.Dart) where
  Adj := triAdj F
  symm := by
    constructor
    rintro (x|d) (y|e) h
    · exact SimpleGraph.Adj.symm (G := G) h
    · exact h
    · exact h
    · obtain ⟨f,i,j,h₁,h₂,h₃⟩ := h
      exact ⟨f,j,i,h₂,h₁,zig_symm h₃⟩
  loopless := by
    constructor
    rintro (x|d) h
    · exact G.irrefl h
    · obtain ⟨f,i,j,h₁,h₂,h₃⟩ := h
      have hij := F.order.injective (h₁.symm.trans h₂)
      exact h₃.1 (by simpa using hij)

theorem triangulateAdj (F : FaceSystem G) (x y : V) :
    (triangulate F).Adj (.inl x) (.inl y) ↔ G.Adj x y := Iff.rfl

theorem triangulateConnected (F : FaceSystem G) (h : G.Connected) :
    (triangulate F).Connected := by
  let ι : G →g triangulate F := ⟨Sum.inl, fun {x y} => (triangulateAdj F x y).mpr⟩
  obtain ⟨v, hv⟩ := (G.connected_iff_exists_forall_reachable).mp h
  refine ((triangulate F).connected_iff_exists_forall_reachable).mpr ⟨ι v, ?_⟩
  rintro (x|d)
  · exact (hv x).map ι
  · have ha : (triangulate F).Adj (ι d.fst) (.inr d) := Or.inl rfl
    exact ((hv d.fst).map ι).trans ha.reachable

private def facePred {m : ℕ} (i : Fin m) : Fin m :=
  if h : i.val = 0 then ⟨m-1, by omega⟩ else ⟨i.val-1, by omega⟩

private theorem pred_succ {m : ℕ} (i : Fin m) : facePred (faceSucc i) = i := by
  ext
  unfold facePred faceSucc
  split <;> split <;> dsimp at * <;> try omega
  rename_i h
  exact False.elim (Nat.succ_ne_zero i.val h)

/-- At most two neighbors on the cycle and two on alternating diagonals. -/
private theorem zig_bound {m : ℕ} (i : Fin m) :
    ∃ s : Finset (Fin m), s.card ≤ 4 ∧ ∀ j, zig i j → j ∈ s := by
  let p : Fin m := ⟨min (m-i.val) (m-1), by omega⟩
  let q : Fin m := ⟨m-1-i.val, by omega⟩
  refine ⟨{faceSucc i, facePred i, p, q}, ?_, ?_⟩
  · calc
      _ ≤ _ := Finset.card_insert_le _ _
      _ ≤ _ := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
      _ ≤ _ := Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_insert_le _ _) 1) 1
      _ = _ := by rw [Finset.card_singleton]
  · intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hj.2 with h|h|h|h
    · exact Or.inl h.symm
    · exact Or.inr (Or.inl (by rw [← h, pred_succ]))
    · exact Or.inr (Or.inr (Or.inl (by ext; dsimp [p]; omega)))
    · exact Or.inr (Or.inr (Or.inr (by ext; dsimp [q]; omega)))

private theorem fresh_bound (F : FaceSystem G) (d : G.Dart) :
    ∃ s : Finset G.Dart, s.card ≤ 4 ∧ ∀ e, freshAdj F d e → e ∈ s := by
  classical
  obtain ⟨⟨f,i⟩,rfl⟩ := F.order.surjective d
  obtain ⟨s,hs,h⟩ := zig_bound i
  refine ⟨s.image (fun j => F.order ⟨f,j⟩), Finset.card_image_le.trans hs, ?_⟩
  rintro _ ⟨f',i',j,he,rfl,hj⟩
  have ht := F.order.injective he
  cases ht
  exact Finset.mem_image.mpr ⟨j,h j hj,rfl⟩

private theorem old_bound (F : FaceSystem G) {Δ : ℕ} (h : Bounded G Δ) (x : V) :
    ∃ s : Finset (V ⊕ G.Dart), s.card ≤ 3*Δ ∧ ∀ y, triAdj F (.inl x) y → y ∈ s := by
  classical
  obtain ⟨s,hs,hΔ⟩ := h x
  let d (y : s) : G.Dart := ⟨(x,y.val),(hs y.val).mp y.property⟩
  let a : Finset (V ⊕ G.Dart) := s.image Sum.inl
  let b : Finset (V ⊕ G.Dart) := s.attach.image (fun y => Sum.inr (d y))
  let c : Finset (V ⊕ G.Dart) := s.attach.image (fun y => Sum.inr (d y).symm)
  refine ⟨a ∪ (b ∪ c), ?_, ?_⟩
  · have ha : a.card ≤ Δ := Finset.card_image_le.trans hΔ
    have hb : b.card ≤ Δ := Finset.card_image_le.trans (Finset.card_attach.le.trans hΔ)
    have hc : c.card ≤ Δ := Finset.card_image_le.trans (Finset.card_attach.le.trans hΔ)
    have hw := Finset.card_union_le a (b ∪ c)
    have hu := Finset.card_union_le b c
    omega
  · rintro (y|⟨⟨u,v⟩,huv⟩) hy
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨y,(hs y).mpr hy,rfl⟩)
    · apply Finset.mem_union_right
      change x = u ∨ x = v at hy
      rcases hy with rfl|rfl
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr
          ⟨⟨v,(hs v).mpr huv⟩, Finset.mem_attach _ _, rfl⟩)
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨⟨u,(hs u).mpr huv.symm⟩, Finset.mem_attach _ _, rfl⟩)

/-- Old vertices gain two neighbors per corner. A fresh vertex meets two old
vertices, at most two cycle neighbors and at most two diagonal neighbors. -/
theorem triangulateBound (F : FaceSystem G) {Δ : ℕ} (h : Bounded G Δ) :
    Bounded (triangulate F) (max (3 * Δ) 6) := by
  classical
  rintro (x|d)
  · obtain ⟨s,hs,hcover⟩ := old_bound F h x
    refine ⟨s.filter ((triangulate F).Adj (.inl x)), ?_,
      (Finset.card_filter_le _ _).trans (hs.trans (le_max_left _ _))⟩
    intro y
    rw [Finset.mem_filter]
    exact ⟨And.right, fun hy => ⟨hcover y hy,hy⟩⟩
  · obtain ⟨s,hs,hcover⟩ := fresh_bound F d
    let t : Finset (V ⊕ G.Dart) := s.image Sum.inr
    let b := insert (Sum.inl d.fst) (insert (Sum.inl d.snd) t)
    have hb : b.card ≤ 6 := by
      calc
        _ ≤ _ := Finset.card_insert_le _ _
        _ ≤ _ := Nat.add_le_add_right (Finset.card_insert_le _ _) _
        _ ≤ _ := Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_image_le.trans hs) 1) 1
    refine ⟨b.filter ((triangulate F).Adj (.inr d)), ?_,
      (Finset.card_filter_le _ _).trans (hb.trans (le_max_right _ _))⟩
    intro y
    rw [Finset.mem_filter]
    refine ⟨And.right, fun hy => ⟨?_,hy⟩⟩
    simp only [b, Finset.mem_insert]
    cases y with
    | inl v =>
      change v = d.fst ∨ v = d.snd at hy
      rcases hy with rfl|rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    | inr e => exact Or.inr (Or.inr (Finset.mem_image.mpr ⟨e, hcover _ hy, rfl⟩))

def outerFace (F : FaceSystem G) : Fin F.count := ⟨0,F.nonempty⟩

def outerA (F : FaceSystem G) : G.Dart :=
  F.order ⟨outerFace F, ⟨0, by have := F.ge (outerFace F); omega⟩⟩

def outerB (F : FaceSystem G) : G.Dart :=
  F.order ⟨outerFace F, ⟨1, by have := F.ge (outerFace F); omega⟩⟩

def outerC (F : FaceSystem G) : G.Dart :=
  F.order ⟨outerFace F, ⟨F.len (outerFace F)-1, by have := F.ge (outerFace F); omega⟩⟩

/-- An all-new triangle from the first ear of the first polygon. -/
theorem outerTriangle (F : FaceSystem G) :
    (triangulate F).Adj (.inr (outerA F)) (.inr (outerB F)) ∧
    (triangulate F).Adj (.inr (outerB F)) (.inr (outerC F)) ∧
    (triangulate F).Adj (.inr (outerC F)) (.inr (outerA F)) := by
  have hm := F.ge (outerFace F)
  refine ⟨⟨outerFace F,_,_,rfl,rfl,?_,Or.inl ?_⟩,
          ⟨outerFace F,_,_,rfl,rfl,?_,Or.inr (Or.inr (Or.inl ?_))⟩,
          ⟨outerFace F,_,_,rfl,rfl,?_,Or.inl ?_⟩⟩
  all_goals simp only [Ne, Fin.ext_iff, faceSucc]
  all_goals first | omega | (split <;> first | rfl | omega)

/-- The two strip triangles incident to the i-th step of a boundary walk. -/
theorem stripTriangles (F : FaceSystem G) (f : Fin F.count) (i : Fin (F.len f)) :
    let d := F.order ⟨f,i⟩
    let e := F.order ⟨f,faceSucc i⟩
    (triangulate F).Adj (.inl d.fst) (.inl d.snd) ∧
    (triangulate F).Adj (.inl d.fst) (.inr d) ∧
    (triangulate F).Adj (.inl d.snd) (.inr d) ∧
    (triangulate F).Adj (.inl d.snd) (.inr e) ∧
    (triangulate F).Adj (.inr d) (.inr e) := by
  exact ⟨(F.order ⟨f,i⟩).adj, Or.inl rfl, Or.inr rfl, Or.inl (F.next f i),
    ⟨f,i,faceSucc i,rfl,rfl, by
      have hm := F.ge f
      simp only [Ne, Fin.ext_iff, faceSucc]
      split <;> dsimp <;> omega, Or.inl rfl⟩⟩

end PlanarHost
