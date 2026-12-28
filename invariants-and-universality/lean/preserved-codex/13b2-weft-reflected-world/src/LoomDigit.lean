import LoomSignals
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Loom
open IU11121.Forcing IU11121.Extension FirstTrace StemCode Cross Construction Reading Rise
variable {V E : ZFCModel.{0}} {X Y U A B H K T S a b c f g i j k x y z : V.obj}
variable {F R L P N D Q p q r d s t u v w n m l π τ : V.obj}
variable {W : Stock V} {e : Inclusion V E} {G : Set V.obj}

open SyntaxAll Fragment IU11121.Forcing.Syntax
variable {φ ψ : Formula} {D₀ : V.obj} {O : IU11121.Forcing.Order V.toSets}


def ReadAt (V : ZFCModel.{0}) (e : Inclusion V E) (G : Set V.obj)
    (θ : Formula) (π Q D U F x : V.obj) (t : E.obj) :=
  ∃ r, Drawn V e G θ Q D U F x r ∧ Execute E E.omega E.empty E.one (e.j π) r t

theorem draw_up {M : ZFCModel.{0}} (j : Inclusion E M) (i : Inclusion V M)
    (l : ∀ x, j.j (e.j x) = i.j x) (h : Grid V π) (q : Numbering V B k)
    {D' : E.obj} {W' : Stock E} (v : Triple W' D') {r : E.obj}
    (w : Drawn V e G φ Q D U F x r)
    (a : Entry E E.omega (C E) E.empty E.one (e.j π) (e.j k) D' r) :
    Drawn V i G φ Q D U F x (j.j r) ∧
      Entry M M.omega (C M) M.empty M.one (i.j π) (i.j k) (j.j D') (j.j r) := by
  have g := entry_up j (grid_up h e) v (q.up e) a
  rw [l,l] at g
  exact ⟨⟨old_real j w.1,fun n b => by rw [←l,j.mem]; exact w.2 n b⟩,g⟩

theorem draw_iff {r' : E.obj} (w : Drawn V e G φ Q D U F x r')
    {v t : E.obj} (a : Entry E E.omega (C E) E.empty E.one (e.j π) (e.j k) v r')
    (d : E.mem t (C E)) :
    Lookup E E.omega (C E) (e.j k) v t ↔ ReadAt V e G φ π Q D U F x t := by
  rw [evaluate_entry a d]
  refine ⟨fun z => ⟨_,w,z⟩,?_⟩
  rintro ⟨r,y,u⟩
  exact drawn_unique y w ▸ u

theorem at_prefix_entry {T₁ T₂ : V.obj} (s : Cross.Stage V P L T D₀ Q R a) (m : Mounted s Y X T₁ T₂)
    (g : Generic (internalOrder s.it.orderOn) G)
    (w : Sheet s.site π k N U F) (A : Stock (s.world g)) (e : Encodes φ Rise.Light)
    (b₀ : V.empty ∈ G) (p₀ : V.mem p P) (pr : Bank13B2.Prefix V p a y)
    (l : y ∈ G) (q : V.atPair p a x) :
    let h := s.before g
    let E := s.world g
    let j := checkInclusion s.site h
    Triple A (h.name x) ∧ E.mem (h.name x) (h.name Y) ∧
      ∃ r, Drawn V j (Cross.segment V G Q) φ s.site.carrier s.site.edges U F x r ∧
        Entry E E.omega (C E) E.empty E.one (j.j π) (j.j k) (h.name x) r := by
  intro h E j
  obtain ⟨W,c,_,o,_⟩ := m.evaluated g A
  obtain ⟨_,_,d,rfl,j₀⟩ := ((s.it.conditions _).mp p₀).2 _ _ q
  obtain rfl := same_prefix d pr
  have v : V.mem _ Q := (s.left _).mpr ⟨(s.it.projections.restrict _ s.here _ _ p₀ d).1,prefix_early d⟩
  have t := o.names _ ⟨_,⟨l,v⟩,j₀⟩
  obtain ⟨W',r⟩ := w.1 h A
  refine ⟨t,?_,draw_entry e s.site w h ⟨b₀,blank_at s.it s.left⟩ ?_⟩
  · exact c.symm ▸ (W.valid _).mpr t
  exact r.symm ▸ (W'.valid _).mpr t

end IU13B2.Dyadic.InternalTree.Loom
