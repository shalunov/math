import ICStrict

namespace IU842
universe u
variable {V : Type u} [S : L.Structure V] {z w a b c d x y : V}

variable {i j k n f g p r s : V} {X Y Z : V → Prop}

def nsum (z w i j k : V) := size w (joinTag z w (members i) (members j)) k
def nprod (w i j k : V) := size w (box i j) k

namespace ZF
variable (h : ZF z w)
include h

theorem sizeEmpty (no : ∀ a, ¬ X a) : size w X z := by
  have t : X = members z := funext fun a => propext (iff_of_false (no a) (h.empty _))
  rw [t]
  exact h.natSize h.zero

theorem sizeInsert (ny : named Y) (sx : size w X i) (p : V) (np : ¬ X p)
    (defn : ∀ t, Y t ↔ X t ∨ t = p) (ij : succ i j) : size w Y j := by
  have : Nonempty V := ⟨z⟩
  obtain ⟨ni,f,hf,sf⟩ := sx
  let P := fun t a => G f t a ∨ t = p ∧ a = i
  have neq {t a : V} (ta : G f t a) : t ≠ p := fun eq => np (eq ▸ (hf.1.typed ta).1)
  have ne {t a : V} (ta : G f t a) : a ≠ i :=
    fun eq => h.irreflexive i (eq ▸ (hf.1.typed ta).2)
  obtain ⟨g,fg,pg⟩ := h.assignOn ny P (by fm) (members j) (by
    intro t yt
    rcases (defn _).mp yt with xt|rfl
    · obtain ⟨a,ta⟩ := hf.1.val xt
      exact ⟨a,.inl ta,fun _ tb => hf.1.unique
        (tb.resolve_right fun b => neq ta b.1) ta xt⟩
    · exact ⟨i,.inr ⟨rfl,rfl⟩,fun _ tb =>
        (tb.resolve_left fun q => neq q rfl).2⟩) (by
    rintro _ _ _ (ta|⟨_,rfl⟩)
    · exact (ij _).mpr (.inl (hf.1.typed ta).2)
    · exact (ij _).mpr (.inr rfl))
  refine ⟨h.nextMem ni ij,g,⟨fg,?_⟩,?_⟩
  · intro a b t at' bt
    rcases ((pg _ _).mp at').2 with af|⟨ap,ti⟩ <;>
      rcases ((pg _ _).mp bt).2 with bf|⟨bp,ti'⟩
    · exact hf.2 _ _ _ af bf
    · exact (ne af ti').elim
    · exact (ne bf ti).elim
    · exact ap.trans bp.symm
  · intro a aj
    rcases (ij _).mp aj with ai|rfl
    · obtain ⟨t,ta⟩ := sf _ ai
      exact ⟨t,(pg _ _).mpr ⟨(defn t).mpr (.inl (hf.1.typed ta).1),.inl ta⟩⟩
    · exact ⟨p,(pg _ _).mpr ⟨(defn p).mpr (.inr rfl),.inr ⟨rfl,rfl⟩⟩⟩

theorem tagOne (nx : named X) (empty : ∀ a, ¬ Y a) :
    equip X (joinTag z w X Y) := by
  have : Nonempty V := ⟨z⟩
  obtain ⟨f,ff,pf⟩ := h.assignOn nx (op z) (by fm) (joinTag z w X Y) (by
    intro x _
    obtain ⟨p,o⟩ := h.opExists z x
    exact ⟨p,o,fun _ t => h.opSingle t o⟩)
    (fun x _ xx o => ⟨x,.inl ⟨o,xx⟩⟩)
  refine ⟨f,⟨ff,fun _ _ _ a b =>
    (opUnique ((pf _ _).mp a).2 ((pf _ _).mp b).2).2⟩,?_⟩
  rintro _ ⟨x,⟨o,xx⟩|⟨_,yx⟩⟩
  · exact ⟨x,(pf _ _).mpr ⟨xx,o⟩⟩
  · exact (empty x yx).elim

theorem sumZero (ni : N w i) : nsum z w i z i :=
  ⟨ni,h.equipSymm (h.namedTag (.ofSet i) (.ofSet z))
    (h.tagOne (.ofSet i) (Y := members z) h.empty)⟩

theorem sumStep (s : nsum z w i j k) (jr : succ j r) (kt : succ k n) :
    nsum z w i r n := by
  obtain ⟨p,hp⟩ := h.opExists w j
  apply h.sizeInsert (h.namedTag (.ofSet i) (.ofSet r)) s p _ _ kt
  · rintro ⟨t,⟨o,_⟩|⟨o,tj⟩⟩
    · exact h.wne (opUnique hp o).1
    · exact h.irreflexive j ((opUnique o hp).2 ▸ tj)
  · intro a
    constructor
    · rintro ⟨t,⟨o,ti⟩|⟨o,tr⟩⟩
      · exact .inl ⟨t,.inl ⟨o,ti⟩⟩
      rcases (jr _).mp tr with tj|rfl
      · exact .inl ⟨t,.inr ⟨o,tj⟩⟩
      · exact .inr (h.opSingle o hp)
    · rintro (⟨t,⟨o,ti⟩|⟨o,tj⟩⟩|rfl)
      · exact ⟨t,.inl ⟨o,ti⟩⟩
      · exact ⟨t,.inr ⟨o,(jr _).mpr (.inl tj)⟩⟩
      · exact ⟨j,.inr ⟨hp,(jr _).mpr (.inr rfl)⟩⟩

theorem sumUnique (s : nsum z w i j k) (t : nsum z w i j n) : k = n :=
  h.sizeUnique (h.namedTag (.ofSet i) (.ofSet j)) s t

theorem sumExists (ni : N w i) (nj : N w j) : ∃! k, nsum z w i j k := by
  have : Nonempty V := ⟨z⟩
  obtain ⟨k,hk⟩ := h.induct (fun j => ∃ k, nsum z w i j k) (by fm)
    ⟨i,h.sumZero ni⟩ (by
      rintro a b _ ab ⟨r,s⟩
      obtain ⟨n,_,rn⟩ := h.next s.1
      exact ⟨n,h.sumStep s ab rn⟩) j nj
  exact ⟨k,hk,fun _ t => h.sumUnique t hk⟩
end ZF
end IU842
