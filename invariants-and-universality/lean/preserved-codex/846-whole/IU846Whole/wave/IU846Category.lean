import IU846DenseSection

/-! A test for the category law, without an input test. The covering array
uses the internal injection of histories and the existing shifted budget. -/
open FirstOrder FirstOrder.Language IU841 IU841.Link
namespace IU846.Dense
universe u
variable {M : Type u} [Language.graph.Structure M] {d : Data M}
  {K L U x Q : M}

theorem categoryTest (h : d.Inputs K) (hl : d.fair L) :
    ∃ V, d.test L V ∧ ∀ x, E x d.C → categoryRow d V x := by
  obtain ⟨H,wh⟩ := wordSet h.zf
  obtain ⟨g,ig⟩ := (zf842 h.zf).countableHistory
  obtain ⟨f,ff,all⟩ := maskArray h hl wh g
  obtain ⟨V,tv,inside⟩ := representativeUnion h hl ff
  refine ⟨V,tv,fun x xc => sectionComeager h ig tv x ?_⟩
  intro n a na i y ni yc p
  obtain ⟨T,⟨_,it⟩,_⟩ := ff.2 _ ni
  obtain ⟨k,b,nk,_,kb,emb⟩ := inside n a na i T it
  apply emb x y
  apply (levelRect h wh nk (((all i T it).2 k b).mp kb).2 xc yc).mpr
  exact fun j jk => p j (natSub h.zf nk _ jk)

theorem categoryFull (h : d.Inputs K) (law : BaireLaw d Q) (row : categoryRow d U x) :
    ∃ A, sub A d.Y ∧ spec A (d.hit U x) ∧ ap Q A d.I := by
  obtain ⟨A,ay,sa⟩ := h.sectionSet U x
  obtain ⟨B,sb⟩ := pullSet h A
  obtain ⟨D,⟨dc,f,g,seq,nd,cover⟩,inside⟩ := row
  refine ⟨A,ay,sa,(law.2.2 A ay).mpr ⟨B,sb,?_,f,g,seq,nd,?_⟩⟩
  · intro t bt
    obtain ⟨_,ty,_⟩ := (sb t).mp ((memDef _ _).mp bt)
    exact (binary822 h t).mpr (apTyped h.quotientMap.1 ty).1
  · intro t bt nt
    apply cover t bt
    intro td
    obtain ⟨y,⟨_,ty⟩,_⟩ := h.quotientMap.2 t ((binary822 h t).mp (dc t td))
    exact nt ((memDef _ _).mpr ((sb _).mpr
      ⟨y,ty,(sa _).mpr ⟨t,ty,inside t ((memDef _ _).mp td)⟩⟩))

theorem allTapes (h : d.Inputs K) :
    ∃ L V, d.fair L ∧ d.test L V ∧
      (∀ x, E x d.C → categoryRow d V x) ∧
      ∀ Q, BaireLaw d Q → ∀ x, E x d.C →
        ∃ A, sub A d.Y ∧ spec A (d.hit V x) ∧ ap Q A d.I := by
  obtain ⟨L,hl⟩ := fair h
  obtain ⟨V,tv,all⟩ := categoryTest h hl
  exact ⟨L,V,hl,tv,all,fun _ law x xc => categoryFull h law (all x xc)⟩

end IU846.Dense
