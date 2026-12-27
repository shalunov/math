import WGuest1796

/-! A table for arbitrary named groups enumerated by at most κ many names.
All equalities, products, and neighborhoods are coded by Boolean values.
Equal tables give an actual injective continuous graph reflecting tests. -/
noncomputable section
namespace FixedCardinal.SectionHost
open Cardinal EastonBV EastonBV.Name IU1631 IU1632 Ascent
universe u

structure Enumeration (M : WTests.{u}) where
  d : Label.{u} → W.{u}
  full : ∀ i, mem (d i) M.carrier = ⊤
  onto : ∀ x, mem x M.carrier ≤ ⨆ i, beq x (d i)

variable {M N : WTests.{u}}

abbrev Table := Label.{u} × Label.{u} × Label.{u} → C.{u} × C.{u} × C.{u} × C.{u}

def code (f : Enumeration M) : Table.{u} := fun ⟨i,j,k⟩ =>
  (beq (f.d i) (f.d j),beq M.unit (f.d i),beq (M.prod (f.d i) (f.d j)) (f.d k),
    mem (f.d i) (M.U j))

def correspond (f : Enumeration M) (g : Enumeration N) : W.{u} :=
  .sup Label (fun i => pair (f.d i) (g.d i)) (fun _ => ⊤)

def Embeds (N M : WTests.{u}) : Prop :=
  ∃ F, Morph ⊤ M N F ∧ InjectiveGraph M N F

variable {f : Enumeration M} {g : Enumeration N} {x y z : W.{u}} {b : C.{u}}

lemma give_edge (i : Label.{u}) (h : b ≤ beq x (f.d i)) (k : b ≤ beq y (g.d i)) :
    b ≤ edge M N (correspond f g) x y := by
  refine le_inf (le_inf ((le_inf (Ascent.flip h) (le_top.trans (f.full i).ge)).trans
    (mem_congr_item _ _ _)) ((le_inf (Ascent.flip k) (le_top.trans (g.full i).ge)).trans
    (mem_congr_item _ _ _))) ?_
  change b ≤ ⨆ a, (⊤ : C) ⊓ beq (pair x y) (pair (f.d a) (g.d a))
  exact le_iSup_of_le i (le_inf le_top (pair_congr h k))

lemma use_edge {r : C.{u}} (p : b ≤ edge M N (correspond f g) x y)
    (h : ∀ i, b ⊓ (beq x (f.d i) ⊓ beq y (g.d i)) ≤ r) : b ≤ r := by
  have q : b ≤ ⨆ a, (⊤ : C) ⊓ beq (pair x y) (pair (f.d a) (g.d a)) := p.trans inf_le_right
  simp only [top_inf_eq,canonicalPair_beq_eq] at q
  apply (le_inf le_rfl q).trans
  rw [inf_iSup_eq]
  exact iSup_le h

lemma cover_onto (f : Enumeration M) {r : C.{u}} (p : b ≤ mem x M.carrier)
    (h : ∀ i, b ⊓ beq x (f.d i) ≤ r) : b ≤ r := by
  apply (le_inf le_rfl (p.trans (f.onto x))).trans
  rw [inf_iSup_eq]
  exact iSup_le h

theorem transfer (e : code f = code g) : Embeds N M := by
  have eq (i j : Label.{u}) : beq (f.d i) (f.d j) = beq (g.d i) (g.d j) :=
    congrArg Prod.fst (congrFun e (i,j,j))
  have one (i : Label.{u}) : beq M.unit (f.d i) = beq N.unit (g.d i) :=
    congrArg (fun a => a.2.1) (congrFun e (i,i,i))
  have mul (i j k : Label.{u}) : beq (M.prod (f.d i) (f.d j)) (f.d k) =
      beq (N.prod (g.d i) (g.d j)) (g.d k) := congrArg (fun a => a.2.2.1) (congrFun e (i,j,k))
  have ueq (i j : Label.{u}) : mem (f.d i) (M.U j) = mem (g.d i) (N.U j) :=
    congrArg (fun a => a.2.2.2) (congrFun e (i,j,j))
  refine ⟨correspond f g,⟨?_,?_,?_,?_,?_,?_⟩,?_⟩
  · intro x
    apply cover_onto f (x := x) inf_le_right
    exact fun i => le_iSup_of_le (g.d i) (give_edge i inf_le_right (diag _ _))
  · intro x y z
    rw [top_inf_eq]
    apply use_edge (x := x) (y := y) (f := f) (g := g) inf_le_left
    intro i
    apply use_edge (x := x) (y := z) (f := f) (g := g) (inf_le_left.trans inf_le_right)
    intro j
    refine comp (inf_le_left.trans (inf_le_right.trans inf_le_right))
      (comp ?_ (Ascent.flip (inf_le_right.trans inf_le_right)))
    rw [← eq]
    exact comp (y := x) (Ascent.flip (inf_le_left.trans (inf_le_right.trans inf_le_left)))
      (inf_le_right.trans inf_le_left)
  · apply cover_onto f M.one.ge
    exact fun i => give_edge i inf_le_right (inf_le_right.trans_eq (one i))
  · intro x y v w
    rw [top_inf_eq]
    apply use_edge (x := x) (y := y) (f := f) (g := g) inf_le_left
    intro i
    apply use_edge (x := v) (y := w) (f := f) (g := g) (inf_le_left.trans inf_le_right)
    intro j
    apply cover_onto f (x := M.prod (f.d i) (f.d j))
      (le_top.trans ((le_inf (f.full i).ge (f.full j).ge).trans (M.closed _ _)))
    intro k
    apply give_edge k
    · refine comp ?_ inf_le_right
      exact (inf_le_left.trans (le_inf (inf_le_left.trans (inf_le_right.trans inf_le_left))
        (inf_le_right.trans inf_le_left))).trans (M.cong _ _ _ _)
    · refine comp ?_ (inf_le_right.trans_eq (mul i j k))
      exact (inf_le_left.trans (le_inf (inf_le_left.trans (inf_le_right.trans inf_le_right))
        (inf_le_right.trans inf_le_right))).trans (N.cong _ _ _ _)
  · intro j
    refine le_iSup_of_le j (le_iInf fun x => le_iInf fun y => le_himp_iff.mpr ?_)
    rw [top_inf_eq]
    apply use_edge (x := x) (y := y) (f := f) (g := g) inf_le_left
    intro i
    exact (le_inf (Ascent.flip (inf_le_right.trans inf_le_right))
      (((le_inf (inf_le_right.trans inf_le_left) (inf_le_left.trans inf_le_right)).trans
        (mem_congr_item _ _ _)).trans_eq (ueq i j))).trans (mem_congr_item _ _ _)
  · intro j
    refine le_iSup_of_le j (le_iInf fun x => le_iInf fun y => le_himp_iff.mpr ?_)
    rw [top_inf_eq]
    apply use_edge (x := x) (y := y) (f := f) (g := g) inf_le_left
    intro i
    exact (le_inf (Ascent.flip (inf_le_right.trans inf_le_left))
      (((le_inf (inf_le_right.trans inf_le_right) (inf_le_left.trans inf_le_right)).trans
        (mem_congr_item _ _ _)).trans_eq (ueq i j).symm)).trans (mem_congr_item _ _ _)
  · intro x y z
    apply use_edge (x := x) (y := z) (f := f) (g := g) inf_le_left
    intro i
    apply use_edge (x := y) (y := z) (f := f) (g := g) (inf_le_left.trans inf_le_right)
    intro j
    refine comp (inf_le_left.trans (inf_le_right.trans inf_le_left))
      (comp ?_ (Ascent.flip (inf_le_right.trans inf_le_left)))
    rw [eq]
    exact comp (y := z) (Ascent.flip (inf_le_left.trans (inf_le_right.trans inf_le_right)))
      (inf_le_right.trans inf_le_right)

end FixedCardinal.SectionHost
