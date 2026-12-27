import IU611Statement

/-! Absolute membership facts for transitive inclusions. These are lemmas
about actual embeddings between membership structures. No assumption of
elementarity, Choice or external well-foundedness is involved. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

open IU16410
namespace IU611
universe u v
variable {N : Sets.{u}} {M : Sets.{v}} [zn : ZF N] [zm : ZF M]

structure Inclusion (N : Sets.{u}) (M : Sets.{v}) where
  up : N.obj → M.obj
  injective : ∀ {a b}, up a = up b → a = b
  members : ∀ x a, M.mem x (up a) ↔ ∃ b, N.mem b a ∧ up b = x

namespace Inclusion
variable (j : Inclusion N M) {a b f x y t r : N.obj}

def Full (j : Inclusion N M) (a : N.obj) := ∀ u, M.sub u (j.up a) → ∃ v, j.up v = u

omit zn zm in
@[simp] theorem mem : M.mem (j.up x) (j.up a) ↔ N.mem x a := by
  rw [j.members]
  constructor
  · rintro ⟨b,hb,h⟩
    exact j.injective h ▸ hb
  exact fun h => ⟨x,h,rfl⟩

omit zn zm in
theorem sub : M.sub (j.up a) (j.up b) ↔ N.sub a b := by
  constructor
  · exact fun h i hi => j.mem.mp (h _ (j.mem.mpr hi))
  intro h i hi
  obtain ⟨x,hx,rfl⟩ := (j.members _ _).mp hi
  exact j.mem.mpr (h x hx)

omit zn zm in
theorem trans : M.isTrans (j.up a) ↔ N.isTrans a := by
  constructor
  · exact fun h i hi => j.sub.mp (h _ (j.mem.mpr hi))
  intro h i hi
  obtain ⟨x,hx,rfl⟩ := (j.members _ _).mp hi
  exact j.sub.mpr (h x hx)

@[simp] theorem empty : j.up N.empty = M.empty := by
  apply zm.ext
  intro i
  rw [j.members]
  exact iff_of_false (fun ⟨_,h,_⟩ => zn.empty_spec _ h) (zm.empty_spec _)

@[simp] theorem pair : j.up (N.pair a b) = M.pair (j.up a) (j.up b) := by
  apply zm.ext
  intro i
  rw [j.members,zm.pair_spec]
  constructor
  · rintro ⟨x,h,rfl⟩
    exact ((zn.pair_spec ..).mp h).imp (congrArg j.up) (congrArg j.up)
  rintro (rfl|rfl)
  · exact ⟨a,(zn.pair_spec ..).mpr (.inl rfl),rfl⟩
  exact ⟨b,(zn.pair_spec ..).mpr (.inr rfl),rfl⟩

@[simp] theorem ordered : j.up (N.ordered x y) = M.ordered (j.up x) (j.up y) := by
  simp [Sets.ordered,Sets.singleton]

@[simp] theorem edge : M.atPair (j.up f) (j.up x) (j.up y) ↔ N.atPair f x y := by
  rw [Sets.atPair,←j.ordered,j.mem]
  rfl

theorem evaluate (h : GraphOn N f a) (hx : N.mem x a) :
    M.app (j.up f) (j.up x) = j.up (N.app f x) := by
  apply zm.application _ _ _ (j.edge.mpr (h.2 _ hx))
  intro y hy
  obtain ⟨t,ht,e⟩ := (j.members _ _).mp hy
  obtain ⟨u,_,rfl⟩ := h.1 _ ht
  rw [j.ordered] at e
  obtain ⟨rfl,k⟩ := And.intro (j.injective (orderedEq.mp e).1) (orderedEq.mp e).2
  exact k.symm

theorem graphUp (h : GraphOn N f a) : GraphOn M (j.up f) (j.up a) := by
  constructor
  · intro t ht
    obtain ⟨u,hu,rfl⟩ := (j.members _ _).mp ht
    obtain ⟨x,hx,rfl⟩ := h.1 _ hu
    exact ⟨_,j.mem.mpr hx,by rw [j.ordered,j.evaluate h hx]⟩
  intro t ht
  obtain ⟨x,hx,rfl⟩ := (j.members _ _).mp ht
  rw [j.evaluate h hx,j.edge]
  exact h.2 x hx

theorem mapUp (h : N.Map f a b) : M.Map (j.up f) (j.up a) (j.up b) := by
  refine ⟨(j.graphUp (graph h)).1,?_⟩
  intro t ht
  obtain ⟨x,hx,rfl⟩ := (j.members _ _).mp ht
  rw [j.evaluate (graph h) hx,j.edge,j.mem]
  exact h.2 x hx

theorem mapDown (h : M.Map (j.up f) (j.up a) (j.up b)) : N.Map f a b := by
  have out (x) (hx : N.mem x a) :
      N.mem (N.app f x) b ∧ N.atPair f x (N.app f x) ∧
      M.app (j.up f) (j.up x) = j.up (N.app f x) := by
    obtain ⟨k,l⟩ := h.2 _ (j.mem.mpr hx)
    obtain ⟨y,hy,e⟩ := (j.members _ _).mp k
    rw [←e,j.edge] at l
    have eq := zn.application _ _ _ l (fun u hu => j.injective
      (((val (graph h) (j.edge.mpr hu)).2).trans e.symm))
    rw [eq]
    exact ⟨hy,l,e.symm⟩
  refine ⟨?_,fun x hx => ⟨(out x hx).1,(out x hx).2.1⟩⟩
  intro u hu
  obtain ⟨i,hi,e⟩ := h.1 _ (j.mem.mpr hu)
  obtain ⟨x,hx,rfl⟩ := (j.members _ _).mp hi
  rw [(out _ hx).2.2,←j.ordered] at e
  exact ⟨x,hx,j.injective e⟩

theorem atMostUp (h : N.AtMost a b) : M.AtMost (j.up a) (j.up b) := by
  obtain ⟨f,hf,hi⟩ := h
  refine ⟨_,j.mapUp hf,?_⟩
  intro u v hu hv e
  obtain ⟨x,hx,rfl⟩ := (j.members _ _).mp hu
  obtain ⟨y,hy,rfl⟩ := (j.members _ _).mp hv
  rw [j.evaluate (graph hf) hx,j.evaluate (graph hf) hy] at e
  exact congrArg _ (hi x y hx hy (j.injective e))

theorem fullOfInjection (full : j.Full b) (h : N.AtMost a b) : j.Full a := by
  obtain ⟨f,hf,hi⟩ := h
  intro u hu
  obtain ⟨v,hv⟩ := zm.separation (F.ex (F.conj (.mem 0 2) (F.edge 3 0 1)))
    (push u (env (j.up f))) (j.up b)
  have spec (x) : M.mem x v ↔ M.mem x (j.up b) ∧
      ∃ t, M.mem t u ∧ M.atPair (j.up f) t x := by simp [hv,push,env]
  obtain ⟨w,e⟩ := full v (fun x hx => ((spec _).mp hx).1)
  obtain ⟨t,ht⟩ := zn.separation (T.mem (.app 1 0) 2) (push f (env w)) a
  have spec' (x) : N.mem x t ↔ N.mem x a ∧ N.mem (get N f x) w := by
    simp [ht,T.eval,push,env]
  refine ⟨t,zm.ext _ _ (fun x => ?_)⟩
  constructor
  · intro h
    obtain ⟨y,hy,rfl⟩ := (j.members _ _).mp h
    obtain ⟨hya,hyw⟩ := (spec' _).mp hy
    rw [getMap hf hya,←j.mem,e,spec] at hyw
    obtain ⟨z,hz,k⟩ := hyw.2
    obtain ⟨i,hii,rfl⟩ := (j.members _ _).mp (hu _ hz)
    have eq := hi y i hya hii (val (graph hf) (j.edge.mp k)).2
    exact eq.symm ▸ hz
  intro hx
  obtain ⟨y,hy,rfl⟩ := (j.members _ _).mp (hu _ hx)
  rw [j.mem,spec',getMap hf hy,←j.mem (x := N.app f y),e,spec]
  exact ⟨hy,j.mem.mpr (hf.2 _ hy).1,_,hx,j.edge.mpr (hf.2 _ hy).2⟩

end Inclusion
end IU611
