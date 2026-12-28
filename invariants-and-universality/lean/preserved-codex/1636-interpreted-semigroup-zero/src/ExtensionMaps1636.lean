import ExtensionOmega1636

/-! An indexed graph descends to the internal universe. In contrast to
a presentation by globally chosen points, one input can use many indices. -/
noncomputable section
namespace IU.Model1636.Extension
open Cardinal EastonBV EastonBV.Name IU1632
open scoped Classical
variable {A I : Type} [CompleteBooleanAlgebra A] (U : Ultra A)
    {X Y : Name A} {r s : I → Name A} {p : A}

theorem productB (x y : Name A) : mem (pair x y) (prodName X Y) = mem x X ⊓ mem y Y := by
  simp only [prodName,mem,idx,item,weight,iSup_prod,canonicalPair_beq_eq,
    iSup_inf_eq,inf_iSup_eq]
  rw [iSup_comm]
  apply iSup_congr;intro i;apply iSup_congr;intro j;exact inf_inf_inf_comm _ _ _ _

theorem zip_arr (h : Listing X r) (k : ∀ i, (⊤ : A) ≤ mem (s i) Y) :
    Arr (obj U (zipName r s)) (obj U X) (obj U Y) := by
  constructor
  · intro z hz
    obtain ⟨a,rfl⟩ := onto U z
    rw [prod_obj,mem_obj]
    rw [mem_obj,zipName,list_mem] at hz
    refine U.up (iSup_le fun i => member (revN le_rfl) ?_) hz
    rw [productB];exact le_inf (h.entry i) (le_top.trans (k i))
  intro z hz
  obtain ⟨a,rfl⟩ := onto U z
  have hm : mem a X ≤ ⨆ y, mem y Y ⊓ mem (pair a y) (zipName r s) := by
    rw [h.covers]
    exact iSup_le fun i => le_iSup_of_le (s i)
      (le_inf (le_top.trans (k i)) (zip_one _ _ i _ _ le_rfl reflN))
  obtain ⟨y,hy⟩ := (witness U ((Stable.inside Y).and (stable_edge _ a))).mp (U.up hm hz)
  obtain ⟨ht,he⟩ := (both U).mp hy
  refine ⟨obj U y,⟨ht,(edge_obj U ..).mpr he⟩,fun w hw => ?_⟩
  obtain ⟨b,rfl⟩ := onto U w
  exact (eq_obj U).mpr (U.up (zip_single h s a b y) (U.meet ((edge_obj U ..).mp hw.2) he))

theorem zip_flip (x y : Obj U) :
    Edge (obj U (zipName r s)) x y ↔ Edge (obj U (zipName s r)) y x := by
  obtain ⟨a,rfl⟩ := onto U x
  obtain ⟨b,rfl⟩ := onto U y
  rw [edge_obj,edge_obj,zip_at,zip_at]
  exact iff_of_eq (congrArg U.holds (iSup_congr fun _ => inf_comm _ _))

theorem zip_iso (h : Listing X r) (k : Listing Y s) :
    Surj (obj U (zipName r s)) (obj U X) (obj U Y) ∧
    Inj (obj U (zipName r s)) (obj U X) (obj U Y) := by
  have f := zip_arr U h (Y := Y) (s := s) fun i => k.entry i
  have g := zip_arr U k (Y := X) (s := r) fun i => h.entry i
  refine ⟨⟨f,fun y hy => ?_⟩,⟨f,fun _ _ _ _ _ e l =>
    g.unique ((zip_flip U ..).mp e) ((zip_flip U ..).mp l)⟩⟩
  obtain ⟨x,hx,he⟩ := g.value hy
  exact ⟨x,hx,(zip_flip U ..).mpr he⟩

theorem zip_reduce {x y : Name A} {q : A}
    (h : p ≤ mem (pair x y) (zipName r s))
    (k : ∀ i (t : A), t ≤ p → t ≤ beq x (r i) → t ≤ beq y (s i) → t ≤ q) : p ≤ q := by
  have hr := le_inf (le_refl p) h
  rw [zip_at,inf_iSup_eq] at hr
  exact hr.trans (iSup_le fun i => k i _ inf_le_left
    (inf_le_right.trans inf_le_left) (inf_le_right.trans inf_le_right))
end IU.Model1636.Extension
