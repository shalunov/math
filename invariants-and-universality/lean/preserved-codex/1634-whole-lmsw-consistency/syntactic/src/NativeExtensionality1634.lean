import NativeMatches1634

/-! Extensionality in the particular quotient, for all ground names.
No external induction on the membership relation is needed. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
namespace IU1634.Native
open IU16410 (ZFCModel)
open IU16410.ZFCModel IU11121.Forcing
variable {V : ZFCModel.{0}} {P : Poset V} {G : Set V.obj}
  {p q x y z : V.obj}

theorem ground_decides (c : Coded V P) (g : Generic P G) {R : V.obj → Prop}
    (d : DP (singleC V) R) : ∃ p ∈ G, DecidesAt P R p := by
  obtain ⟨A,_,a,_⟩ := c
  obtain ⟨S,s⟩ := V.defineSet A R d
  obtain ⟨p,hp,h|k⟩ := g.ground S
  · exact ⟨p,hp,.inl ((s _).mp h).2⟩
  · exact ⟨p,hp,.inr fun q l u => k q l ((s q).mpr ⟨(a q).mpr l.1,u⟩)⟩

def Escape (P : Poset V) (p x y : V.obj) :=
  ∃ a, Entry P p a x ∧ Misses P (fun q => InName P q a y) p

theorem escapeDP (c : Coded V P) : Internal3 V (Escape P) := by
  intro X C p x y i j k
  apply DP.some
  apply DP.both (entryDP c i.up (DF.here _) j.up)
  apply DP.every
  apply DP.imp (refinesDP c (DF.here _) i.up.up)
  exact (inNameDP c (DF.here _) (DF.here _).up k.up.up).neg

theorem escape_impossible (g : Generic P G)
    (s : ∀ u, g.mem u (g.name x) → g.mem u (g.name y)) (h : p ∈ G) :
    ¬ Escape P p x y := by
  rintro ⟨a,⟨t,l,i⟩,k⟩
  have m : Member P G a y := s _ ((g.members _ _).mpr ⟨a,t,g.weaker p h t l,i,rfl⟩)
  obtain ⟨q,hq,r⟩ := m
  obtain ⟨w,_,u,v⟩ := g.directed p h q hq
  exact k w u (r.mono v)

theorem forward_of_subset (c : Coded V P) (g : Generic P G)
    (s : ∀ u, g.mem u (g.name x) → g.mem u (g.name y)) :
    ∃ p ∈ G, Forward P (Linked P) p x y := by
  obtain ⟨p,hp,h|m⟩ := ground_decides c g
    (escapeDP c (DF.input V) (DF.const _ x) (DF.const _ y))
  · exact (escape_impossible g s hp h).elim
  refine ⟨p,hp,?_⟩
  intro q a l e
  by_cases r : ∃ w, Refines P w q ∧ InName P w a y
  · obtain ⟨w,k,b,i,f⟩ := r
    exact ⟨w,b,k,i,(link_iff c).mpr ⟨k.1,f⟩⟩
  exact (m q l ⟨a,e,fun w k f => r ⟨w,k,f⟩⟩).elim

theorem forward_mono {R : V.obj → V.obj → V.obj → Prop}
    (h : Forward P R p x y) (l : Refines P q p) : Forward P R q x y :=
  fun _ _ u e => h _ _ (u.trans l) e

theorem extensional (c : Coded V P) (g : Generic P G)
    (a b : g.Domain) (h : ∀ u, g.mem u a ↔ g.mem u b) : a = b := by
  obtain ⟨x,rfl⟩ := (readback g).2.1 a
  obtain ⟨y,rfl⟩ := (readback g).2.1 b
  obtain ⟨p,hp,f⟩ := forward_of_subset c g (fun u => (h u).mp)
  obtain ⟨q,hq,r⟩ := forward_of_subset c g (fun u => (h u).mpr)
  obtain ⟨w,hw,i,j⟩ := g.directed p hp q hq
  exact g.name_eq.mpr ⟨w,hw,((link_iff c).mp (link_of_forward c i.1
    (forward_mono f i) (forward_mono r j))).2⟩

end IU1634.Native
