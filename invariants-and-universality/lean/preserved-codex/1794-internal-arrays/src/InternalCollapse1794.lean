import WorldCardinals1794

/-! Collapse the very same World into the public PSet hierarchy.
The representation is transitive and the ordered pairs are Kuratowski
pairs. No set-theoretic satisfaction theorem is needed for this collapse. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension.Internal
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632
universe u
variable {B I : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}}
  {κ θ : Cardinal.{u}} {G : Generic M B}


def Unordered (x y t : World G) : Prop :=
  ∀ z : World G, Belongs z t ↔ z = x ∨ z = y

def Kuratowski (G : Generic M B) (c : PairClosed M B) : Prop :=
  ∀ x y : World G, ∃ s t : World G,
    Unordered x x s ∧ Unordered x y t ∧ Unordered s t (ordered c x y)

theorem or_truth (a b : B) : Truth (a ⊔ b) (fun _ G => G.holds a ∨ G.holds b) := by
  unfold Truth
  filter_upwards [has ({a,b} : Set B)] with M hm G
  refine ⟨fun h => ?_,fun h => h.elim (G.mono le_sup_left) (G.mono le_sup_right)⟩
  have he : sSup ({a,b} : Set B) = a ⊔ b := by rw [sSup_insert,sSup_singleton]
  obtain ⟨x,hx,_,h'⟩ := G.joins _ hm (G.mono he.ge h)
  rcases Set.mem_insert_iff.mp hx with rfl|h''
  · exact Or.inl h'
  · exact Or.inr ((Set.mem_singleton_iff.mp h'') ▸ h')

def oneSet (x : Name B) := insertTop x empty
def twoSet (x y : Name B) := insertTop x (oneSet y)

theorem one_mem (z x : Name B) : mem z (oneSet x) = beq z x := by
  have he : mem z empty = ⊥ := iSup_eq_bot.mpr fun i => PEmpty.elim i
  rw [oneSet,mem_insertTop,he,sup_bot_eq]

theorem two_truth (x y z : Name B) :
    Truth (mem z (twoSet x y)) (fun _ G => Same G z x ∨ Same G z y) := by
  rw [twoSet,mem_insertTop,one_mem]
  exact or_truth _ _

theorem kuratowski : ∀ᶠ M in club, ∀ G : Generic M B, ∀ c : PairClosed M B, Kuratowski G c := by
  have h := diagonal fun x : Name B => diagonal fun y : Name B =>
    (own (twoSet x y)).and (diagonal fun z => two_truth x y z)
  filter_upwards [h,diagonal (fun x : Name B => own (oneSet x))] with M hm ho G c x y
  have two (u v : Name B) (hu : Own M u) (hv : Own M v) :
      Unordered (value G _ hu) (value G _ hv) (value G _ (hm _ hu _ hv).1) := by
    intro z
    refine Quotient.inductionOn z ?_
    rintro ⟨a,ha⟩
    exact ((hm _ hu _ hv).2 _ ha G).trans (or_congr value_eq.symm value_eq.symm)
  refine Quotient.inductionOn₂ x y ?_
  rintro ⟨a,ha⟩ ⟨b,hb⟩
  refine ⟨value G _ (ho a ha),value G _ (hm _ ha _ hb).1,?_,two _ _ ha hb,
    two _ _ (ho _ ha) (hm _ ha _ hb).1⟩
  intro z
  refine Quotient.inductionOn z ?_
  rintro ⟨u,hu⟩
  change G.holds (mem u (oneSet a)) ↔ value G _ hu = value G _ ha ∨ value G _ hu = value G _ ha
  rw [one_mem,or_self,value_eq]

variable (w : WellFounded (@Belongs B _ M G))

def collapse : World G → PSet.{u+1} :=
  w.fix (C := fun _ => PSet.{u+1}) fun x rec =>
    PSet.mk {y : World G // Belongs y x} (fun y => rec _ y.property)

theorem collapse_mem (a : PSet.{u+1}) (x : World G) :
    a ∈ collapse w x ↔ ∃ y : World G, Belongs y x ∧ a.Equiv (collapse w y) := by
  rw [show collapse w x = PSet.mk {y : World G // Belongs y x}
    (fun y => collapse w y.val) from WellFounded.fix_eq _ _ _,PSet.mem_def]
  exact ⟨fun ⟨t,h⟩ => ⟨_,t.property,h⟩,fun ⟨y,h,e⟩ => ⟨⟨_,h⟩,e⟩⟩

theorem collapse_eq (he : Extensional G) (x y : World G) :
    (collapse w x).Equiv (collapse w y) ↔ x = y := by
  refine ⟨?_,fun e => e ▸ PSet.Equiv.refl _⟩
  induction x using w.induction generalizing y with
  | h x ih =>
    intro e
    apply he
    intro z
    constructor
    · intro hz
      have h := (PSet.equiv_iff_mem.mp e).mp
        ((collapse_mem w (collapse w z) x).mpr ⟨z,hz,PSet.Equiv.refl _⟩)
      obtain ⟨t,ht,et⟩ := (collapse_mem w _ y).mp h
      exact (ih z hz t et).symm ▸ ht
    · intro hz
      have h := (PSet.equiv_iff_mem.mp e).mpr
        ((collapse_mem w (collapse w z) y).mpr ⟨z,hz,PSet.Equiv.refl _⟩)
      obtain ⟨t,ht,et⟩ := (collapse_mem w _ x).mp h
      exact ih t ht z et.symm ▸ ht

theorem collapse_belongs (he : Extensional G) (x y : World G) :
    collapse w x ∈ collapse w y ↔ Belongs x y := by
  rw [collapse_mem]
  exact ⟨fun ⟨z,hz,e⟩ => ((collapse_eq w he x z).mp e).symm ▸ hz,
    fun h => ⟨x,h,PSet.Equiv.refl _⟩⟩

theorem collapse_two {x y z : World G} (h : Unordered x y z) :
    (collapse w z).Equiv ({collapse w x,collapse w y} : PSet) := by
  apply PSet.equiv_iff_mem.mpr
  intro a
  rw [collapse_mem,PSet.mem_pair]
  constructor
  · rintro ⟨t,ht,e⟩
    rcases (h t).mp ht with rfl|rfl
    · exact Or.inl e
    · exact Or.inr e
  · rintro (e|e)
    · exact ⟨x,(h x).mpr (Or.inl rfl),e⟩
    · exact ⟨y,(h y).mpr (Or.inr rfl),e⟩

theorem collapse_pair {c : PairClosed M B} (h : Kuratowski G c) (x y : World G) :
    (collapse w (ordered c x y)).Equiv
      ({{collapse w x},{collapse w x,collapse w y}} : PSet) := by
  obtain ⟨s,t,hs,ht,hu⟩ := h x y
  have es : (collapse w s).Equiv ({collapse w x} : PSet) := by
    apply PSet.equiv_iff_mem.mpr
    intro z
    rw [PSet.equiv_iff_mem.mp (collapse_two w hs),PSet.mem_pair,PSet.mem_singleton,or_self]
  have et := collapse_two w ht
  apply PSet.equiv_iff_mem.mpr
  intro z
  rw [PSet.equiv_iff_mem.mp (collapse_two w hu),PSet.mem_pair,PSet.mem_pair]
  exact or_congr ⟨fun e => e.trans es,fun e => e.trans es.symm⟩
    ⟨fun e => e.trans et,fun e => e.trans et.symm⟩

def universeSet : PSet.{u+1} := PSet.mk (World G) (collapse w)

theorem transitive {x y : PSet.{u+1}} (hx : x ∈ universeSet w) (hy : y ∈ x) :
    y ∈ universeSet w := by
  obtain ⟨a,e⟩ := PSet.mem_def.mp hx
  obtain ⟨b,_,h⟩ := (collapse_mem w _ a).mp ((PSet.equiv_iff_mem.mp e).mp hy)
  exact PSet.mem_def.mpr ⟨b,h⟩

end IU1794.Extension.Internal
end
