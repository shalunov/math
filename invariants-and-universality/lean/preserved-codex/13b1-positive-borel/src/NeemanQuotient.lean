import NeemanSeparation
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6500000
open IU16410 IU16410.ZFCModel IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
variable {M : ZFCModel.{0}} {Q κ Λ E F H T l r U q μ : M.obj}

/-- The actual internal D* and its relation, without first making a
well-foundedness assumption about a copied pre-extender. -/
structure Classes (M : ZFCModel.{0}) (F T U q μ : M.obj) : Prop where
  map : M.Map q T U
  onto : M.Onto q T U
  equality : ∀ p v, M.mem p T → M.mem v T →
    (M.app q p = M.app q v ↔ ShortExtenderRead M F p v true)
  membership : ∀ p v, M.mem p T → M.mem v T →
    (M.atPair μ (M.app q p) (M.app q v) ↔ ShortExtenderRead M F p v false)
  separates : ∀ x y, M.mem x U → M.mem y U → x ≠ y →
    ∃ z, M.mem z U ∧ ((M.atPair μ z x ∧ ¬ M.atPair μ z y) ∨
      (M.atPair μ z y ∧ ¬ M.atPair μ z x))

theorem classes (t : Terms M Q κ Λ E T)
    (c : Cube M κ Λ E F H) (rect : Rectangles M Q κ E F) (dom : TestDomain M Q κ F)
    (dec : Decoder M Q κ Λ E F l r) (h : Local M Q) (bounds : Bounds M Q) (kq : M.mem κ Q) :
    ∃ U q μ, Classes M F T U q μ := by
  obtain ⟨I,eq⟩ := actual_short_test_graph (P := T) (E₂ := F) true
  obtain ⟨R,mem⟩ := actual_short_test_graph (P := T) (E₂ := F) false
  have ext p v (pt : M.mem p T) (vt : M.mem v T) :=
    (eq.2 _ _ pt vt).trans (test_extensionality t c rect dom dec h bounds kq pt vt)
  have equiv : InternalEquiv M T I := by
    refine ⟨fun x u => (ext x x u u).mpr (fun _ _ => Iff.rfl),?_,?_⟩
    · intro p v pt vt k
      exact (ext v p vt pt).mpr fun i it => ((ext p v pt vt).mp k i it).symm
    intro x y z a b d e f
    exact (ext x z a d).mpr fun i it =>
      ((ext x y a b).mp e i it).trans ((ext y z b d).mp f i it)
  obtain ⟨U,q,μ,m,o,a,b⟩ := relation_descends_to_internal_quotient (L := R) equiv (by
    intro x x' y y' xt xt' yt yt' i j
    rw [mem.2 _ _ xt yt,mem.2 _ _ xt' yt']
    exact (atomic_congruence t c rect dom xt xt' yt ((eq.2 _ _ xt xt').mp i)).2.trans
      ((ext y y' yt yt').mp j x' xt'))
  have read p v (pt : M.mem p T) (vt : M.mem v T) : M.atPair μ (M.app q p) (M.app q v) ↔ ShortExtenderRead M F p v false := (b p v pt vt).trans (mem.2 _ _ pt vt)
  refine ⟨_,_,_,m,o,fun _ _ pt vt => (a _ _ pt vt).trans (eq.2 _ _ pt vt),read,?_⟩
  intro x y xu yu ne
  obtain ⟨p,pt,rfl⟩ := o x xu
  obtain ⟨v,vt,rfl⟩ := o y yu
  by_contra bad
  apply ne
  refine (a _ _ pt vt).mpr ((ext _ _ pt vt).mpr ?_)
  intro i it
  rw [←read _ _ it pt,←read _ _ it vt]
  exact ⟨fun z => Classical.byContradiction fun no =>
    bad ⟨_,(m.2 _ it).1,.inl ⟨z,no⟩⟩,fun z => Classical.byContradiction fun no =>
    bad ⟨_,(m.2 _ it).1,.inr ⟨z,no⟩⟩⟩

theorem preextender_quotient
    (c : Cube M κ Λ E F H) (rect : Rectangles M Q κ E F) (dom : TestDomain M Q κ F)
    (dec : Decoder M Q κ Λ E F l r) (h : Local M Q) (bounds : Bounds M Q) (kq : M.mem κ Q) :
    ∃ T U q μ, Terms M Q κ Λ E T ∧ Classes M F T U q μ := by
  obtain ⟨T,t⟩ := terms M Q κ Λ E
  obtain ⟨_,_,_,a⟩ := classes t c rect dom dec h bounds kq
  exact ⟨_,_,_,_,t,a⟩

end IU13B1.Neeman
