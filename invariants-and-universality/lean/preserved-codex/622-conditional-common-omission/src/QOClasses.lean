import QORows
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2200000
set_option maxRecDepth 6500

open IU16410 IU621
namespace IU622Bind
universe u

variable {M : Sets.{u}} {mode : IU622.Mode} {L : IU622.Data M mode}
  {A B a b i x y r s S T q : M.obj}

def GraphRow (L : IU622.Data M mode) (i s : M.obj) :=
  ∀ b, M.mem b s ↔ GraphClass L i b

def GraphUnion (L : IU622.Data M mode) (T : M.obj) :=
  ∀ b, M.mem b T ↔ ∃ i y, M.mem i L.κ ∧ M.mem y L.C ∧ IU622.ClassOf M L.E L.C i y b

def RowsInject (L : IU622.Data M mode) :=
  ∀ i, M.mem i L.κ → ∀ s, GraphRow L i s → M.AtMost s L.C

def AvoidsQuotient (L : IU622.Data M mode) :=
  ∃ q T, IU611.Quotient M L.C q ∧ GraphUnion L T ∧ ¬ M.AtMost q T

theorem image_set (h : ZF M) (e : Iso M A B) (sa : M.sub a A) :
    ∃ b, e.Image a b := by
  obtain ⟨f,_,u⟩ := e.image_graph h
  exact ⟨_,u _ sa⟩

theorem select_iff (h : ZF M) (e : Iso M A B) (w : Iso M S T)
    (sa : ∀ a, M.mem a S → M.sub a A)
    (v : ∀ a, M.mem a S → e.Image a (M.app w.f a)) :
    (∃ f, M.Map f S A ∧ ∀ a, M.mem a S → M.mem (M.app f a) a) ↔
    (∃ g, M.Map g T B ∧ ∀ b, M.mem b T → M.mem (M.app g b) b) := by
  constructor
  · rintro ⟨f,mf,k⟩
    obtain ⟨t,mt,ut⟩ := h.comp w.back mf
    obtain ⟨g,mg,ug⟩ := h.comp mt e.map
    refine ⟨g,mg,?_⟩
    intro b hb
    obtain ⟨a,ha,rfl⟩ := w.onto _ hb
    rw [ug _ hb,ut _ hb,w.left _ ha]
    exact (v _ ha _).mpr ⟨_,k _ ha,rfl⟩
  · rintro ⟨g,mg,k⟩
    obtain ⟨t,mt,ut⟩ := h.comp w.map mg
    obtain ⟨f,mf,uf⟩ := h.comp mt e.back
    refine ⟨f,mf,?_⟩
    intro a ha
    rw [uf _ ha,ut _ ha]
    exact (e.image_inv (v a ha) (sa _ ha) _).mpr ⟨_,k _ (w.map.2 _ ha).1,rfl⟩

namespace Conj
variable (c : Conj L)

theorem row_image (h : ZF M) (hi : M.mem i L.κ) (u : Row M c.E i r)
    (v : c.w.Image r s) : GraphRow L i s := by
  intro b
  rw [v]
  constructor
  · rintro ⟨a,ha,rfl⟩
    have t := (u _).mp ha
    exact (c.row_class h hi t.sub).mp t
  · intro t
    obtain ⟨a,ha,rfl⟩ := c.w.onto _ ((h.power _ _).mpr (graph_sub t))
    exact ⟨a,(u _).mpr ((c.row_class h hi ((h.power _ _).mp ha)).mpr t),rfl⟩

theorem row_iso (h : ZF M) (hi : M.mem i L.κ) (u : Row M c.E i r) :
    ∃ s, GraphRow L i s ∧ ∃ w : Iso M r s, ∀ a, M.mem a r → M.app w.f a = M.app c.w.f a := by
  have sr : M.sub r (M.power (Cantor M)) :=
    fun _ ha => (h.power _ _).mpr ((u _).mp ha).sub
  obtain ⟨s,v⟩ := image_set h c.w sr
  exact ⟨s,c.row_image h hi u v,c.w.cut h sr v⟩

theorem classify_iff (h : ZF M) : Classifiable M L.κ c.E ↔ RowsInject L := by
  constructor
  · intro one i hi s v
    obtain ⟨r,u⟩ := h.row c.E i
    obtain ⟨s',w,d,_⟩ := c.row_iso h hi u
    have eq := h.ext s s' (fun b => (v b).trans (w b).symm)
    subst s'
    exact (d.change_bound h c.e).mp (one i hi r u)
  · intro one i hi r u
    obtain ⟨s,v,d,_⟩ := c.row_iso h hi u
    exact (d.change_bound h c.e).mpr (one i hi s v)

theorem family_sub (hs : Family M L.κ c.E S) (a) (ha : M.mem a S) : M.sub a (Cantor M) := by
  obtain ⟨_,_,v⟩ := (hs _).mp ha
  exact v.sub

/-- A single image map on sets. The map is independent of the tag. -/
theorem family_iso (h : ZF M) (hs : Family M L.κ c.E S) :
    ∃ T, GraphUnion L T ∧ ∃ w : Iso M S T, ∀ a, M.mem a S → M.app w.f a = M.app c.w.f a := by
  have sub : M.sub S (M.power (Cantor M)) :=
    fun _ ha => (h.power _ _).mpr (c.family_sub hs _ ha)
  obtain ⟨T,v⟩ := image_set h c.w sub
  refine ⟨T,?_,c.w.cut h sub v⟩
  intro b
  rw [v]
  constructor
  · rintro ⟨a,ha,rfl⟩
    obtain ⟨i,hi,u⟩ := (hs _).mp ha
    obtain ⟨y,hy,k⟩ := (c.row_class h hi u.sub).mp u
    exact ⟨i,y,hi,hy,k⟩
  · rintro ⟨i,y,hi,hy,k⟩
    have t : GraphClass L i b := ⟨y,hy,k⟩
    obtain ⟨a,ha,rfl⟩ := c.w.onto _ ((h.power _ _).mpr (graph_sub t))
    have cl := (c.row_class h hi ((h.power _ _).mp ha)).mpr t
    exact ⟨a,(hs _).mpr ⟨i,hi,cl⟩,rfl⟩

theorem selector_iff (h : ZF M) (hs : Family M L.κ c.E S) :
    Selection M S ↔ Recipient.GraphSelector L := by
  obtain ⟨T,ht,w,t⟩ := c.family_iso h hs
  have use := select_iff h c.e w (c.family_sub hs) (by
    intro a ha
    rw [t _ ha]
    exact c.image _ (c.family_sub hs a ha))
  constructor
  · intro u
    obtain ⟨g,m,k⟩ := use.mp u
    exact ⟨T,g,ht,m,k⟩
  · rintro ⟨U,g,hu,m,k⟩
    have eq := h.ext U T (fun b => (hu b).trans (ht b).symm)
    subst U
    exact use.mpr ⟨g,m,k⟩

theorem avoids_iff [IU611.ZF M] (hs : Family M L.κ c.E S) (zero : QuotientZero M q) :
    (¬ M.AtMost q S) ↔ AvoidsQuotient L := by
  have h := from611 M
  obtain ⟨T,ht,w,_⟩ := c.family_iso h hs
  have eq (Q) (hq : IU611.Quotient M L.C Q) : M.AtMost q S ↔ M.AtMost Q T := by
    obtain ⟨g,mg,gi,go⟩ := equinumQuotient L.cantor hq zero
    obtain ⟨d,_⟩ := Iso.of_bij h mg gi go
    exact d.inv.change_bound h w
  constructor
  · intro no
    obtain ⟨C,Q,_,hc,hq,_⟩ := IU611.setsExist M
    have same := h.ext C L.C (fun x => (hc x).trans (L.cantor x).symm)
    subst C
    exact ⟨Q,T,hq,ht,fun inj => no ((eq Q hq).mpr inj)⟩
  · rintro ⟨Q,U,hq,hu,no⟩
    have same := h.ext U T (fun b => (hu b).trans (ht b).symm)
    subst U
    exact fun inj => no ((eq Q hq).mp inj)

end Conj
end IU622Bind
