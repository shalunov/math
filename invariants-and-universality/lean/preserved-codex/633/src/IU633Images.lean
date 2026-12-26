import IU633Quot
open IU16410 IU823FO Classical
noncomputable section
namespace IU633FO
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 1800000
set_option maxRecDepth 3500

def img (M : Model.{u}) (X : M.obj) (f : M.obj → M.obj) :=
  pick M.empty fun Y => ∀ y, M.mem y Y ↔ ∃ x, M.mem x X ∧ y = f x

theorem img_mem {f : M.obj → M.obj} (X : M.obj) (d : V (base M) f) (y : M.obj) :
    M.mem y (img M X f) ↔ ∃ x, M.mem x X ∧ y = f x := by
  obtain ⟨Y,h⟩ := replace X d
  have he : img M X f = Y :=
    pick_spec (p:=fun Y => ∀ y, M.mem y Y ↔ ∃ x, M.mem x X ∧ y = f x)
      h (fun Z k => M.ext _ _ fun x => (k x).trans (h x).symm)
  rw [he]; exact h y

theorem imgDef {X : Γ → M.obj} {f : Γ → M.obj → M.obj} (d : V A X)
    (h : V A.up.up.up (fun a => f a.1.1.1 a.2)) :
    V A (fun a => img M (X a) (f a)) := by
  unfold img
  apply V.pick (V.const _)
  apply D.all; apply D.iff
  · fo
  apply D.ex; apply D.and
  · exact (V.last _).mem d.up.up.up
  · exact (V.last _).up.eq h

def cutSet (M : Model.{u}) (X : M.obj) (p : M.obj → Prop) :=
  pick M.empty fun Y => ∀ x, M.mem x Y ↔ M.mem x X ∧ p x

theorem cut_mem {p : M.obj → Prop} (X : M.obj) (d : D (base M) p) (y : M.obj) :
    M.mem y (cutSet M X p) ↔ M.mem y X ∧ p y := by
  obtain ⟨Y,h⟩ := sep X d
  have he : cutSet M X p = Y :=
    pick_spec (p:=fun Y => ∀ x, M.mem x Y ↔ M.mem x X ∧ p x)
      h (fun Z k => M.ext _ _ fun x => (k x).trans (h x).symm)
  rw [he]; exact h y

theorem cutDef {X : Γ → M.obj} {p : Γ → M.obj → Prop} (d : V A X)
    (h : D A.up.up (fun a => p a.1.1 a.2)) :
    V A (fun a => cutSet M (X a) (p a)) := by
  unfold cutSet
  apply V.pick (V.const _)
  apply D.all; apply D.iff
  · fo
  exact ((V.last _).mem d.up.up).and h

def into (M : Model.{u}) (X Y : M.obj) := ∃ g, (model M).emb g X Y

theorem formEmb {X Y : M.obj} {f : M.obj → M.obj} (d : V (base M) f)
    (map : ∀ x, M.mem x X → M.mem (f x) Y)
    (inj : ∀ x y, M.mem x X → M.mem y X → f x = f y → x = y) :
    ∃ g, (model M).emb g X Y ∧ ∀ x, M.mem x X → M.mem (M.ordered x (f x)) g := by
  obtain ⟨g,h⟩ := replace X ((V.root M).ord d)
  have r {x y} (hxy : M.mem (M.ordered x y) g) : M.mem x X ∧ y = f x := by
    obtain ⟨i,hi,he⟩ := (h _).mp hxy
    obtain ⟨rfl,e⟩ := op_inj (M:=M) he
    exact ⟨hi,e⟩
  have v (x) (hx : M.mem x X) := (h _).mpr ⟨x,hx,rfl⟩
  refine ⟨g,⟨⟨?_,?_,fun x hx => ⟨_,map x hx,v x hx⟩⟩,?_⟩,v⟩
  · intro t ht
    obtain ⟨x,hx,rfl⟩ := (h _).mp ht
    exact (cart_spec (M:=M) _ _ _).mpr ⟨_,_,rfl,hx,map x hx⟩
  · exact fun hb hc => (r hb).2.trans (r hc).2.symm
  · exact fun a b c ha hb => inj a b (r ha).1 (r hb).1 ((r ha).2.symm.trans (r hb).2)

theorem read_mem {X Y g : M.obj} (e : (model M).fn g X Y) {x : M.obj} (hx : M.mem x X) :
    M.mem (read M g x) Y ∧ M.mem (M.ordered x (read M g x)) g := by
  obtain ⟨u,hu,h⟩ := e.2.2 x hx
  unfold IU823FO.read; rw [ pick_spec (p:=M.atPair g x) h (fun _ k => e.2.1 k h)]
  exact ⟨hu,h⟩

theorem full_img {Q X : M.obj} {f : M.obj → M.obj} (d : V (base M) f)
    (s : (model M).full Q X) (map : ∀ x, M.mem x X → M.mem (f x) Q)
    (inj : ∀ x y, M.mem x X → M.mem y X → f x = f y → x = y) :
    (model M).full Q (img M X f) := by
  obtain ⟨_,g,eg,onto⟩ := s
  have v {x} (hx : M.mem x Q) := read_mem (M:=M) eg.1 hx
  have z : V (base M) (fun x => f (read M g x)) := by
    have h : D (base M).up (fun x => ∃ t, t = read M g x.1 ∧ x.2 = f t) := by
      apply D.ex; apply D.and
      · fo
      · apply D.pull (r:=fun x : (M.obj × M.obj) × M.obj => (x.2,x.1.2)) d
        intro w hw
        rcases hw with rfl|⟨u,hu,rfl⟩
        · exact .inr ⟨_,.inl rfl,rfl⟩
        rcases hu with rfl|⟨c,rfl⟩
        · exact .inl rfl
        · exact Ctx.param _ _
    exact h.congr fun x => by simp
  obtain ⟨j,k,hj⟩ := formEmb (X:=Q) (Y:=img M X f) z
    (fun x hx => (img_mem X d _).mpr ⟨_,(v hx).1,rfl⟩)
    (fun x y hx hy eq => eg.2 _ _ _ (v hx).2
      (by rw [inj _ _ (v hx).1 (v hy).1 eq]; exact (v hy).2))
  refine ⟨?_,j,k,?_⟩
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := (img_mem X d _).mp hy
    exact map _ hx
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := (img_mem X d _).mp hy
    obtain ⟨a,ha,e⟩ := onto x hx
    exact ⟨a,ha,by rw [eg.1.2.1 e (v ha).2]; exact hj _ ha⟩

end IU633FO
