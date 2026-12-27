import AllNameTree1794

/-! Range and values in the full hereditary-name interpretation.
Only the original set filter is used. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension.Internal.Ordinary.Total
open Cardinal EastonBV EastonBV.Name
universe u
variable {V C R a b x y z : Obj.{u}}
variable {P B : Type (u+1)} [PartialOrder P] [CompleteBooleanAlgebra B]
  {e : Presentation P B} {k : P → Obj.{u}}

variable {g : Obj.{u}}
variable (e k g)
def selected (b : B) := ∃ p : P, k p ∈ g ∧ e.image p ≤ b

def interpret : Name B → Obj.{u}
  | .sup I f w => .mk {i : I // selected e k g (w i)} fun i => interpret (f i.val)

theorem interpret_mem (n : Name B) (z : Obj.{u}) :
    z ∈ interpret e k g n ↔ ∃ i : n.idx, selected e k g (n.weight i) ∧
      z.Equiv (interpret e k g (n.item i)) := by
  cases n with
  | sup I f w =>
    rw [interpret,PSet.mem_def]
    exact ⟨fun ⟨i,h⟩ => ⟨_,i.property,h⟩,fun ⟨i,hi,h⟩ => ⟨⟨_,hi⟩,h⟩⟩

def GroundTree (V : Obj.{u}) (n : Name B) := Principal e n ∧ pack e k n ∈ V

variable {e k g}

theorem selected_image (o : OrderCode C R k) (r : Reflects e) (h : SetGeneric V C R g) (p : P) :
    selected e k g (e.image p) ↔ k p ∈ g :=
  ⟨fun ⟨q,hq,h'⟩ => h.2.2.1 _ hq _ (o.inside _) ((o.order q p).mpr (r _ _ h')),
    fun hp => ⟨_,hp,le_rfl⟩⟩

theorem ground_tree (o : OrderCode C R k) (r : Reflects e) (ha : a ∈ V) (n : IsName C a) :
    GroundTree e k V (tree e k a) :=
  ⟨principal_tree e k a,(PSet.Mem.congr_left (pack_tree o r n)).mpr ha⟩

theorem value_pack (o : OrderCode C R k) (r : Reflects e) (h : SetGeneric V C R g)
    {n : Name B} (hn : Principal e n) :
    (interpret e k g n).Equiv (evalAt C g (pack e k n)) := by
  induction n with
  | sup I f w ih =>
    rw [Principal] at hn
    apply PSet.Mem.ext
    intro z
    rw [interpret_mem,eval_edge]
    constructor
    · rintro ⟨i,hi,ez⟩
      obtain ⟨p,hp⟩ := (hn i).1
      change selected e k g (w i) at hi
      rw [← hp,selected_image o r h] at hi
      exact ⟨_,_,o.inside p,hi,(pack_mem _ _ _ _).mpr ⟨i,p,hp,.refl _⟩,
        ez.trans (ih _ (hn i).2)⟩
    · rintro ⟨b,q,_,hq,hb,ez⟩
      obtain ⟨i,p,hp,he⟩ := (pack_mem _ _ _ _).mp hb
      obtain ⟨eb,eq⟩ := groundPair_inj he
      exact ⟨i,⟨p,(PSet.Mem.congr_left eq).mp hq,hp.le⟩,
        (ez.trans (eval_congr C g eb)).trans (ih _ (hn i).2).symm⟩

theorem value_tree (o : OrderCode C R k) (r : Reflects e) (h : SetGeneric V C R g)
    (ha : IsName C a) :
    (interpret e k g (tree e k a)).Equiv (evalAt C g a) :=
  (value_pack o r h (principal_tree _ _ _)).trans (eval_congr _ _ (pack_tree o r ha))

theorem full_range (o : OrderCode C R k) (r : Reflects e) (h : SetGeneric V C R g)
    (z : Obj.{u}) :
    z ∈ byNames V C g ↔ ∃ n : Name B, GroundTree e k V n ∧ z.Equiv (interpret e k g n) := by
  rw [in_extension]
  constructor
  · rintro ⟨a,ha,na,ez⟩
    exact ⟨_,ground_tree o r ha na,ez.trans (value_tree o r h na).symm⟩
  · rintro ⟨n,hn,ez⟩
    exact ⟨_,hn.2,pack_name o _ hn.1,ez.trans (value_pack o r h hn.1)⟩

theorem value_pair (e : Presentation P B) (k : P → Obj.{u}) (h : SetGeneric V C R g)
    (o : OrderCode C R k) (x y : Name B) :
    (interpret e k g (pair x y)).Equiv (pairSet (interpret e k g x) (interpret e k g y)) := by
  obtain ⟨w,hw⟩ := h.2.1
  obtain ⟨p,ep⟩ := (o.carrier _).mp (PSet.subset_iff.mp h.1 hw)
  have ht : selected e k g ⊤ := ⟨p,(PSet.Mem.congr_left ep).mp hw,le_top⟩
  have ins (a b : Name B) (z : Obj.{u}) :
      z ∈ interpret e k g (insertTop a b) ↔ z.Equiv (interpret e k g a) ∨ z ∈ interpret e k g b := by
    rw [interpret_mem,interpret_mem,insertTop]
    constructor
    · rintro ⟨i,hi,ez⟩
      cases i with
      | none => exact .inl ez
      | some i => exact .inr ⟨i,hi,ez⟩
    · rintro (ez|⟨i,hi,ez⟩)
      · exact ⟨none,ht,ez⟩
      · exact ⟨some i,hi,ez⟩
  have emp (z : Obj.{u}) : ¬z ∈ interpret e k g empty := by
    rw [interpret_mem]
    exact fun ⟨i,_⟩ => PEmpty.elim i
  have one (a : Name B) : (interpret e k g (insertTop a empty)).Equiv {interpret e k g a} := by
    apply PSet.Mem.ext
    intro z
    rw [ins,or_iff_left (emp z),PSet.mem_singleton]
  have two (a b : Name B) :
      (interpret e k g (insertTop a (insertTop b empty))).Equiv
        {interpret e k g a,interpret e k g b} := by
    apply PSet.Mem.ext
    intro z
    rw [ins,ins,or_iff_left (emp z),PSet.mem_pair]
  apply PSet.Mem.ext
  intro z
  rw [pair,ins,ins,or_iff_left (emp z),pairSet,PSet.mem_pair]
  exact or_congr ⟨fun hz => hz.trans (one x),fun hz => hz.trans (one x).symm⟩
    ⟨fun hz => hz.trans (two x y),fun hz => hz.trans (two x y).symm⟩

end IU1794.Extension.Internal.Ordinary.Total
end
