import IU844Rig
namespace IU844
universe u
variable {M : Type u} [L.Structure M]
variable {A : Arithmetic M} {i j k : Num A} {U V W X Y Z f g : M}
set_option maxHeartbeats 26000000
set_option maxRecDepth 7500

def Size (X : M) (i : Num A) : Prop := Equip i.val X

theorem Size.finite (h : Size X i) : FiniteIn A.w X := ⟨_,i.mem,h⟩
theorem Size.unique (h : Size X i) (p : Size X j) : i = j :=
  Num.ext (Equip.unique h p A.zf A.hw i.mem j.mem)
theorem Size.le (h : Size X i) (p : Size Y j) (inj : Injection X Y) : i ≤ j :=
  A.zf.byInjection A.hw i.mem j.mem
    (((Equip.embeds h).trans inj A.zf).trans (Equip.inverse p A.zf).embeds A.zf)
theorem Size.embeds (h : Size X i) (p : Size Y j) (le : i ≤ j) : Injection X Y :=
  (((Equip.inverse h A.zf).embeds.trans (Sub.embeds le A.zf) A.zf).trans (Equip.embeds p) A.zf)
theorem Size.equip (h : Size X i) (p : Size Y i) : Equip X Y :=
  (Equip.inverse h A.zf).trans p A.zf
theorem Size.move (h : Size X i) (e : Equip X Y) : Size Y i := Equip.trans h e A.zf
theorem Size.self (i : Num A) : Size i.val i := A.zf.equipSelf _
theorem Size.empty (h : EmptySet X) : Size X (0 : Num A) := emptyEquip A.ez h
theorem Size.nonempty (h : Size X i) : 0 < i ↔ InhabitedSet X := by
  obtain ⟨f,⟨mf,onto⟩,_⟩ := h
  constructor
  · intro z
    obtain ⟨x,hx⟩ := mf.1.total z
    exact ⟨x,mf.2 _ _ z hx⟩
  · rintro ⟨x,hx⟩
    obtain ⟨u,hu,_⟩ := onto x hx
    exact A.zf.le_lt A.hw (0 : Num A).mem (A.zf.natSub A.hw i.mem _ hu)
      i.mem (fun v h => absurd h (A.ez v)) hu

theorem Size.singleton (x : M) (single : ∀ a, a ∈ᵐ X ↔ a = x) : Size X (1 : Num A) := by
  have ins : ∀ a, a ∈ᵐ X ↔ a ∈ᵐ A.zero ∨ a = x :=
    fun a => (single a).trans ⟨Or.inr,fun p => p.resolve_left (A.ez _)⟩
  exact (A.zf.equipSelf A.zero).extend A.zf A.so (A.ez _) ins

theorem Size.subset (h : Size X i) (sub : Sub Y X) : ∃ j : Num A, Size Y j := by
  obtain ⟨j,jw,e⟩ := finiteBelow A.zf A.hw h.finite (sub.embeds A.zf)
  exact ⟨⟨j,jw⟩,e⟩

theorem Size.union (h : Size X i) (p : Size Y j) (d : Disj X Y) (un : Union X Y Z) :
    Size Z (i+j) := (Num.add i j).equip A.zf A.hw (i+j).mem h p d un

theorem Size.diff (h : Size X i) (p : Size Y j) (sub : Sub Y X) (d : Diff X Y Z) :
    ∃ k : Num A, Size Z k ∧ i = j+k := by
  obtain ⟨k,sk⟩ := h.subset (Y := Z) (fun x hx => ((d x).1 hx).1)
  refine ⟨k,sk,h.unique (p.union sk (fun x xy xz => ((d x).1 xz).2 xy) ?_)⟩
  intro x
  exact ⟨fun a => (Classical.em (x ∈ᵐ Y)).imp_right (fun b => (d x).2 ⟨a,b⟩),
    fun b => b.elim (sub x) (fun u => ((d x).1 u).1)⟩

theorem Size.product (h : Size X i) (p : Size Y j) (prod : Product X Y Z) :
    Size Z (i*j) := by
  obtain ⟨U,pu,eu⟩ := Num.mul i j
  exact Equip.trans eu (FiniteIn.equip ⟨_,(i*j).mem,eu⟩ A.zf A.hw
    ((Equip.embeds h).product (Equip.embeds p) A.zf pu prod)
    ((Equip.inverse h A.zf).embeds.product (Equip.inverse p A.zf).embeds A.zf prod pu)) A.zf

theorem Size.restrict (p : Size X i) {R : M → Prop}
    (dr : Internal₁ R) : ∃ Y, (∀ x, x ∈ᵐ Y ↔ x ∈ᵐ X ∧ R x) ∧ ∃ j : Num A, Size Y j := by
  obtain ⟨Y,hy⟩ := A.zf.sep R X dr.diag
  exact ⟨Y,hy,p.subset (fun x h => ((hy x).1 h).1)⟩

theorem Size.part (h : Size X i) (le : j ≤ i) :
    ∃ Y, Sub Y X ∧ Size Y j := by
  obtain ⟨f,⟨mf,_⟩,inj⟩ := h
  obtain ⟨Y,hy⟩ := A.zf.image mf j.val
  obtain ⟨g,gg,e⟩ := A.zf.restrict mf.1 le
  refine ⟨Y,Image.subset mf hy,⟨g,⟨⟨gg,?_⟩,?_⟩,?_⟩⟩
  · intro a b aj gb
    exact (hy b).2 ⟨a,aj,(e a aj b).1 gb⟩
  · intro b by'
    obtain ⟨a,aj,fb⟩ := (hy b).1 by'
    exact ⟨a,aj,(e a aj b).2 fb⟩
  · intro a b c ac bc
    exact inj _ _ _ ((e a (gg.domain ac) c).1 ac) ((e b (gg.domain bc) c).1 bc)
end IU844
