import Triangle824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
open IU16410
namespace Brief824.Relative
open Syntax
universe u
variable {M : Sets.{u}} (h : ZF M)

def index (M : Sets.{u}) (a b i : M.obj) :=
  tri M a b ∧ M.Ordinal i ∧ ∃ X E, frame M X E ∧ M.mem (M.ordered a b) X ∧
    Rank.value M X E (M.ordered a b) i

variable {X E Y F a b i j c d : M.obj}
include h
theorem first_bound {S : M.obj} (e : M.atPair S a b) : M.mem a (M.sUnion (M.sUnion S)) :=
  (h.union_spec ..).mpr ⟨M.pair a b,(h.union_spec ..).mpr ⟨_,e,(h.pair_spec ..).mpr (.inr rfl)⟩,
    (h.pair_spec ..).mpr (.inl rfl)⟩

theorem frame_wf (q : frame M X E) : Rank.wf M X E := by
  intro S sub ne
  let B := M.sUnion (M.sUnion S)
  obtain ⟨A,t⟩ := h.separation (someQ (cell 2 1 0)) (fun _ => S) B
  have r : ∀ i, M.mem i A ↔ ∃ j, M.atPair S i j := by
    intro i
    rw [t]
    simp only [some_ok,cell_ok _ h,push]
    exact ⟨And.right,fun z => ⟨z.elim fun _ e => first_bound h e,z⟩⟩
  obtain ⟨x,m⟩ := h.inhabited_of_ne ne
  obtain ⟨a,b,_,rfl⟩ := q.1 _ (sub _ m)
  obtain ⟨i,w,e⟩ := h.foundation A (h.ne_empty ((r a).mpr ⟨b,m⟩))
  obtain ⟨u,v⟩ := (r _).mp w
  obtain ⟨D,k⟩ := h.separation (cell 1 2 0) (push S fun _ => i) B
  have l : ∀ j, M.mem j D ↔ M.atPair S i j := by
    intro j
    rw [k,cell_ok _ h]
    exact ⟨And.right,fun z => ⟨h.bound z,z⟩⟩
  obtain ⟨j,z,d⟩ := h.foundation D (h.ne_empty ((l _).mpr v))
  have g := (l j).mp z
  refine ⟨_,g,?_⟩
  intro y t b
  obtain ⟨c,u,_,rfl⟩ := q.1 _ (sub _ t)
  have f := (earlier_iff h).mp ((q.2 _ _ (sub _ g)).mp ⟨sub _ t,b⟩)
  rcases f.2 with v1|⟨rfl,v2⟩
  · exact e c v1 ((r _).mpr ⟨_,t⟩)
  · exact d _ v2 ((l _).mpr t)

theorem index_exists (u : tri M a b) : ∃ i, index M a b i := by
  obtain ⟨X,E,q,t⟩ := frame_exists h u
  have w := frame_wf h q
  obtain ⟨i,g,k,e⟩ := Rank.total h w _ t
  exact ⟨i,u,Rank.ordinal_values h w k _ t i e,X,E,q,t,g,k,e⟩

/-- Restrict a rank computation to another initial segment. Retain
only nodes belonging to it. Every earlier child still belongs to it. -/
theorem frame_restrict (q : frame M X E) (t : frame M Y F) {x : M.obj}
    (m : M.mem x X) (n : M.mem x Y) (e : Rank.value M X E x i) :
    Rank.value M Y F x i := by
  obtain ⟨G,g,u⟩ := e
  let r := someQ (someQ (both (ord 2 1 0) (both (.mem 1 3) (.mem 1 4))))
  obtain ⟨H,v⟩ := h.separation r (push X fun _ => Y) G
  have s : ∀ a b, M.atPair H a b ↔ M.atPair G a b ∧ M.mem a X ∧ M.mem a Y := by
    intro a b
    rw [Sets.atPair,v]
    simp only [r,some_ok,both_ok,ord_ok _ h,mem_ok,push]
    constructor
    · rintro ⟨z,_,_,f,y⟩
      obtain ⟨rfl,rfl⟩ := h.ordered_inj f
      exact ⟨z,y⟩
    · exact fun z => ⟨z.1,_,_,rfl,z.2⟩
  refine ⟨H,?_,(s ..).mpr ⟨u,m,n⟩⟩
  intro a b z
  obtain ⟨d,m',n'⟩ := (s ..).mp z
  have y := g _ _ d
  have k := fun r => (t.2 _ r n').trans (q.2 _ _ m').symm
  constructor
  · intro r l
    obtain ⟨w,t'⟩ := y.1 r ((k _).mp l)
    exact ⟨w,(s ..).mpr ⟨t',((k _).mp l).1,l.1⟩⟩
  · intro w
    rw [y.2]
    constructor
    · rintro ⟨r,f,u',e',g'⟩
      have o := (k _).mpr u'
      exact ⟨r,f,o,(s ..).mpr ⟨e',u'.1,o.1⟩,g'⟩
    · exact fun ⟨r,f,u',e',g'⟩ => ⟨r,f,(k _).mp u',((s ..).mp e').1,g'⟩

theorem index_lt (u : index M a b i) (v : index M c d j) (w : before M c d a b) :
    M.mem i j := by
  obtain ⟨_,_,X,E,q,m,e⟩ := u
  obtain ⟨_,_,Y,F,t,n,G,g,l⟩ := v
  have r := (t.2 _ _ n).mpr ((earlier_iff h).mpr w)
  obtain ⟨z,k⟩ := (g _ _ l).1 _ r
  obtain rfl := Rank.unique h (frame_wf h t) _ r.1 z i ⟨G,g,k⟩ (frame_restrict h q t m r.1 e)
  exact ((g _ _ l).2 _).mpr ⟨_,_,r,k,.inl rfl⟩

theorem index_injective (u : index M a b i) (v : index M c d i) : a = c ∧ b = d := by
  have r : ¬before M c d a b := fun w => h.no_loop _ (index_lt h u v w)
  have t : ¬before M a b c d := fun w => h.no_loop _ (index_lt h v u w)
  rcases h.compare u.1.1 v.1.1 with rfl|e|e
  · rcases h.compare (tri_second u.1) (tri_second v.1) with f|f|f
    · exact ⟨rfl,f⟩
    · exact False.elim (r ⟨u.1,.inr ⟨rfl,f⟩⟩)
    · exact False.elim (t ⟨v.1,.inr ⟨rfl,f⟩⟩)
  · exact False.elim (r ⟨u.1,.inl e⟩)
  · exact False.elim (t ⟨v.1,.inl e⟩)
end Brief824.Relative
