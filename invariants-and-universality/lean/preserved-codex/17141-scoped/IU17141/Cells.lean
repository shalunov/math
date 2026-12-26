import IU17141.Ear
import IU17141.Plane

/-! Oriented triangular faces for the bounded-degree extension.
Both sides of a bridge have their own darts and their own fresh vertices. -/

namespace PlanarHost
namespace Cells
universe u
open SimpleGraph Sum
variable {V : Type u} {G : SimpleGraph V} (F : FaceSystem G)

def nextD (d : G.Dart) : G.Dart :=
  let p := F.order.symm d
  F.order ⟨p.1,faceSucc p.2⟩

@[simp] theorem next_eq (f : Fin F.count) (i : Fin (F.len f)) :
    nextD F (F.order ⟨f,i⟩) = F.order ⟨f,faceSucc i⟩ := by
  unfold nextD
  rw [Equiv.symm_apply_apply]

theorem head_next (d : G.Dart) : d.snd = (nextD F d).fst := by
  obtain ⟨⟨f,i⟩,rfl⟩ := F.order.surjective d
  rw [next_eq]
  exact F.next _ _

theorem next_bijective : Function.Bijective (nextD F) := by
  let _ := F.order.finite_iff.mp (by infer_instance)
  refine (fun h => ⟨h, Finite.surjective_of_injective h⟩) ?_
  intro d e
  obtain ⟨⟨f,i⟩,rfl⟩ := F.order.surjective d
  obtain ⟨⟨g,j⟩,rfl⟩ := F.order.surjective e
  rw [next_eq,next_eq, F.order.injective.eq_iff, F.order.injective.eq_iff]
  intro h
  have : f = g := congrArg Sigma.fst h
  subst g
  have h' : faceSucc i = faceSucc j := by simpa using h
  have hij : i = j := by
    unfold faceSucc at h'
    rw [Fin.ext_iff] at h'
    split at h' <;> split at h' <;> dsimp at h' <;> omega
  rw [hij]

def inner (d e g : G.Dart) : Prop :=
  ∃ f i j k, d = F.order ⟨f,i⟩ ∧ e = F.order ⟨f,j⟩ ∧ g = F.order ⟨f,k⟩ ∧ ear i j k

def cell : (V ⊕ G.Dart) → (V ⊕ G.Dart) → (V ⊕ G.Dart) → Prop
  | inl x, inl y, inr d | inl y, inr d, inl x | inr d, inl x, inl y =>
    x = d.fst ∧ y = d.snd
  | inr d, inl y, inr e | inl y, inr e, inr d | inr e, inr d, inl y =>
    y = d.snd ∧ nextD F d = e
  | inr d, inr e, inr g => inner F d e g
  | inl _, inl _, inl _ => False

theorem cyclic (x y z) : cell F x y z → cell F y z x := by
  cases x <;> cases y <;> cases z <;> try exact id
  rintro ⟨f,i,j,k,rfl,rfl,rfl,h⟩
  exact ⟨f,j,k,i,rfl,rfl,rfl,ear_rotate h⟩

theorem next_adj (d : G.Dart) :
    (triangulate F).Adj (inr d) (inr (nextD F d)) := by
  obtain ⟨⟨f,i⟩,rfl⟩ := F.order.surjective d
  rw [next_eq]
  exact (stripTriangles F f i).2.2.2.2

theorem adjacent (x y z) : cell F x y z → (triangulate F).Adj x y := by
  rcases x with x|d <;> rcases y with y|e <;> rcases z with z|g
  · exact False.elim
  · rintro ⟨rfl,rfl⟩
    exact g.adj
  · exact fun h => Or.inr h.2
  · rintro ⟨rfl,rfl⟩
    exact Or.inl (head_next F g)
  · exact fun h => Or.inl h.1
  · exact fun h => Or.inr h.1
  · rintro ⟨rfl,rfl⟩
    exact (next_adj F e).symm
  · rintro ⟨f,i,j,k,rfl,rfl,rfl,h⟩
    exact ⟨f,i,j,rfl,rfl,(ear_edge h).1⟩

theorem inner_iff (f : Fin F.count) (i j : Fin (F.len f)) (d : G.Dart) :
    inner F (F.order ⟨f,i⟩) (F.order ⟨f,j⟩) d ↔
      ∃ k, d = F.order ⟨f,k⟩ ∧ ear i j k := by
  constructor
  · rintro ⟨g,a,b,k,h₁,h₂,rfl,h⟩
    have he := F.order.injective h₁
    cases he
    have : j = b := by simpa using F.order.injective h₂
    subst b
    exact ⟨k,rfl,h⟩
  · rintro ⟨k,rfl,h⟩
    exact ⟨f,i,j,k,rfl,rfl,rfl,h⟩

theorem fresh_unique (d e : G.Dart) (h : freshAdj F d e) :
    ∃! z, cell F (inr d) (inr e) z := by
  obtain ⟨f,i,j,rfl,rfl,hz⟩ := h
  by_cases hback : faceSucc j = i
  · refine ⟨inl (F.order ⟨f,j⟩).snd, ⟨rfl,by rw [next_eq,hback]⟩, ?_⟩
    rintro (x|g) ht
    · exact congrArg inl ht.1
    · obtain ⟨k,_,hk⟩ := (inner_iff F f i j g).mp ht
      exact ((ear_edge hk).2 hback).elim
  · obtain ⟨k,hk,hu⟩ := ear_unique (F.ge f) i j hz hback
    refine ⟨inr (F.order ⟨f,k⟩), ⟨f,i,j,k,rfl,rfl,rfl,hk⟩, ?_⟩
    rintro (x|g) ht
    · have he := ht.2
      rw [next_eq] at he
      exact (hback (by simpa using F.order.injective he)).elim
    · obtain ⟨l,rfl,hl⟩ := (inner_iff F f i j g).mp ht
      rw [hu l hl]

theorem unique (x y) (h : (triangulate F).Adj x y) : ∃! z, cell F x y z := by
  rcases x with x|d <;> rcases y with y|e
  · refine ⟨inr ⟨(x,y),h⟩, ⟨rfl,rfl⟩, ?_⟩
    rintro (z|g) ht
    · exact False.elim ht
    · exact congrArg inr (Dart.ext _ _ (Prod.ext ht.1.symm ht.2.symm))
  · change x = e.fst ∨ x = e.snd at h
    obtain ⟨p,rfl⟩ := (next_bijective F).2 e
    rcases h with rfl|rfl
    · refine ⟨inr p, ⟨(head_next F p).symm,rfl⟩, ?_⟩
      rintro (z|g) ht
      · exact ((nextD F p).fst_ne_snd ht.2).elim
      · exact congrArg inr ((next_bijective F).1 ht.2)
    · refine ⟨inl (nextD F p).fst, ⟨rfl,rfl⟩, ?_⟩
      rintro (z|g) ht
      · exact congrArg inl ht.1
      · have he := ht.1.trans (head_next F g)
        rw [ht.2] at he
        exact ((nextD F p).snd_ne_fst he).elim
  · change y = d.fst ∨ y = d.snd at h
    rcases h with rfl|rfl
    · refine ⟨inl d.snd, ⟨rfl,rfl⟩, ?_⟩
      rintro (z|g) ht
      · exact congrArg inl ht.2
      · exact (d.fst_ne_snd ht.1).elim
    · refine ⟨inr (nextD F d), ⟨rfl,rfl⟩, ?_⟩
      rintro (z|g) ht
      · exact (d.snd_ne_fst ht.1).elim
      · exact congrArg inr ht.2.symm
  · exact fresh_unique F _ _ h

/-- Propagate along the strips first, then into the polygons. Each face of
the alternating-ear triangulation touches a polygon boundary edge. -/
theorem dual (h : DualConnected F) (P : V ⊕ G.Dart → V ⊕ G.Dart → Prop)
    (sym : ∀ x y, P x y ↔ P y x) (step : ∀ x y z, cell F x y z → (P x y ↔ P y z)) :
    ∀ x y z w, (triangulate F).Adj x y → (triangulate F).Adj z w → (P x y ↔ P z w) := by
  let Q := fun d : G.Dart => P (inl d.fst) (inl d.snd)
  have left (d : G.Dart) : P (inr d) (inl d.fst) ↔ Q d :=
    step _ _ _ (show cell F (inr d) (inl d.fst) (inl d.snd) from ⟨rfl,rfl⟩)
  have right (d : G.Dart) : P (inr d) (inl d.snd) ↔ Q d :=
    (sym _ _).trans (step (inl d.fst) (inl d.snd) (inr d) ⟨rfl,rfl⟩).symm
  have along (d : G.Dart) : Q d ↔ Q (nextD F d) := by
    refine (right d).symm.trans ((step (inr d) (inl d.snd) (inr (nextD F d))
      ⟨rfl,rfl⟩).trans ((sym _ _).trans ?_))
    rw [head_next F d]
    exact left _
  have old : ∀ d e, Q d ↔ Q e := by
    apply h Q (fun _ => sym _ _)
    intro f i
    rw [← next_eq]
    exact along _
  let r := outerA F
  have bd (d : G.Dart) : P (inr d) (inr (nextD F d)) ↔ Q r :=
    (sym _ _).trans ((step (inr (nextD F d)) (inr d) (inl d.snd)
      ⟨rfl,rfl⟩).trans ((right d).trans (old d r)))
  have onFresh (d e : G.Dart) (de : freshAdj F d e) : P (inr d) (inr e) ↔ Q r := by
    obtain ⟨z,hz,_⟩ := fresh_unique F d e de
    have fst := step _ _ _ hz
    have snd := step _ _ _ (cyclic F _ _ _ hz)
    rcases z with z|g
    · rw [← hz.2]
      exact (sym _ _).trans (bd e)
    · obtain ⟨f,i,j,k,rfl,rfl,rfl,hk⟩ := hz
      have boundary (a : Fin (F.len f)) :
          P (inr (F.order ⟨f,a⟩)) (inr (F.order ⟨f,faceSucc a⟩)) ↔ Q r := by
        rw [← next_eq]
        exact bd _
      rcases ear_boundary hk with hi|hj|hl
      · rw [← hi]
        exact boundary _
      · apply fst.trans
        rw [← hj]
        exact boundary _
      · apply fst.trans
        apply snd.trans
        rw [← hl]
        exact boundary _
  have onMixed (d : G.Dart) (x : V) (hx : x = d.fst ∨ x = d.snd) :
      P (inr d) (inl x) ↔ Q r := by
    refine Iff.trans ?_ (old d r)
    rcases hx with rfl|rfl
    · exact left d
    · exact right d
  have all (x y) (hxy : (triangulate F).Adj x y) : P x y ↔ Q r := by
    rcases x with x|d <;> rcases y with y|e
    · exact old ⟨(x,y), hxy⟩ r
    · exact (sym _ _).trans (onMixed e x hxy)
    · exact onMixed d y hxy
    · exact onFresh d e hxy
  exact fun x y z w hxy hzw => (all x y hxy).trans (all z w hzw).symm

end Cells
end PlanarHost
