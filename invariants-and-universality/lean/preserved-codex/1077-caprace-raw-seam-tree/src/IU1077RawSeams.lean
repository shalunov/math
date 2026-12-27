import IU1077RawDeletion
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace IU1077.Cap.Development.Incidence.Sewing
variable {G : Type} [Group G] {f : E →* G}
namespace Raw
variable {L p q : List (Port f)} {a b c : Port f} {i j k l : ℕ}

/-- The same retained port, indexed in the longer list, has the images
of both old endpoints even if one of them was split. -/
theorem retained_ends (a : Port f) (s : At (p ++ q) i b) :
    insert p q a (corner (p ++ q) i) =
      corner (p ++ a :: mate a :: q) (skipTwo p.length i) ∧
    insert p q a (corner (p ++ q) (i+1)) =
      corner (p ++ a :: mate a :: q) (skipTwo p.length i+1) := by
  rw [insert_corner a s.lt.le,insert_corner a s.lt,push_start,push_end]
  exact ⟨rfl,rfl⟩

theorem link_insert (a : Port f) {x y : Vertex (p ++ q)} (e : Link (p ++ q) k x y) :
    Link (p ++ a :: mate a :: q) k (insert p q a x) (insert p q a y) := by
  obtain ⟨i,b,s,rfl,rfl,rfl⟩ := e
  exact ⟨_,_,retained s a,rfl,retained_ends a s⟩

theorem fresh_absent (hf : Fresh p q a) (x y : Vertex (p ++ q)) :
    ¬ Link (p ++ q) a.key x y := by
  rintro ⟨_,_,s,he,_⟩
  exact (hf _ s.mem).ne he.symm

def base (p q : List (Port f)) := corner (p ++ q) p.length

theorem outward (p q : List (Port f)) (a : Port f) :
    Link (p ++ a :: mate a :: q) a.key (insert p q a (base p q)) (leaf p q a) :=
  ⟨_,_,first p q a,rfl,insert_split p q a,rfl⟩

theorem inward (p q : List (Port f)) (a : Port f) :
    Link (p ++ a :: mate a :: q) a.key (leaf p q a) (insert p q a (base p q)) :=
  ⟨_,_,second p q a,rfl,rfl,(insert_split p q a).trans (split_corner p q a)⟩

/-- No incidence or key is forgotten in passing to the leaf extension. -/
theorem links (x y : Vertex (p ++ a :: mate a :: q)) :
    Link (p ++ a :: mate a :: q) k x y ↔
    (∃ u v, Link (p ++ q) k u v ∧ x = insert p q a u ∧ y = insert p q a v) ∨
    (k = a.key ∧ ((x = insert p q a (base p q) ∧ y = leaf p q a) ∨
                    (x = leaf p q a ∧ y = insert p q a (base p q)))) := by
  constructor
  · rintro ⟨i,b,s,rfl,rfl,rfl⟩
    rcases split_at.mp s with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨oi,t⟩
    · exact .inr ⟨rfl,.inl ⟨(insert_split ..).symm,rfl⟩⟩
    · exact .inr ⟨rfl,.inr ⟨rfl,((insert_split ..).trans (split_corner ..)).symm⟩⟩
    have e : skipTwo p.length (eraseTwo p.length i) = i := by
      unfold outside at oi
      unfold skipTwo eraseTwo; split_ifs <;> omega
    have he := retained_ends a t
    rw [e] at he
    exact .inl ⟨_,_,⟨_,_,t,rfl,rfl,rfl⟩,he.1.symm,he.2.symm⟩
  rintro (⟨u,v,e,rfl,rfl⟩|⟨rfl,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩)
  · exact link_insert a e
  · exact outward p q a
  exact inward p q a

theorem old_iff (h : Stitched f (p ++ q)) (hf : Fresh p q a)
    (x y : Vertex (p ++ q)) :
    Link (p ++ a :: mate a :: q) k (insert p q a x) (insert p q a y) ↔
    Link (p ++ q) k x y := by
  refine ⟨fun e => ?_,link_insert a⟩
  rcases (links _ _).mp e with ⟨u,v,d,he,he'⟩|⟨_,⟨_,he⟩|⟨he,_⟩⟩
  · rwa [insert_injective h hf he,insert_injective h hf he']
  · exact (leaf_new h hf y he.symm).elim
  exact (leaf_new h hf x he.symm).elim

theorem leaf_iff (h : Stitched f (p ++ q)) (hf : Fresh p q a)
    (y : Vertex (p ++ a :: mate a :: q)) :
    Link (p ++ a :: mate a :: q) k (leaf p q a) y ↔
      k = a.key ∧ y = insert p q a (base p q) := by
  constructor
  · intro e
    rcases (links _ _).mp e with ⟨u,_,_,he,_⟩|⟨hk,⟨he,_⟩|⟨_,he⟩⟩
    · exact (leaf_new h hf u he).elim
    · exact (leaf_new h hf _ he).elim
    exact ⟨hk,he⟩
  rintro ⟨rfl,rfl⟩
  exact inward p q a

theorem keys_iff (p q : List (Port f)) (a : Port f) (k : ℕ) :
    (∃ x y, Link (p ++ a :: mate a :: q) k x y) ↔
      (∃ x y, Link (p ++ q) k x y) ∨ k = a.key := by
  constructor
  · rintro ⟨x,y,e⟩
    rcases (links _ _).mp e with ⟨u,v,d,_⟩|⟨he,_⟩
    · exact .inl ⟨_,_,d⟩
    exact .inr he
  rintro (⟨u,v,d⟩|rfl)
  · exact ⟨_,_,link_insert a d⟩
  exact ⟨_,_,outward p q a⟩

end Raw
end IU1077.Cap.Development.Incidence.Sewing
