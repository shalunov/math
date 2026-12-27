import ExpandedValues1794

/-! With the published Raw.label condition keys, identify both recursive
operations with the literal public readName and encode. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension.Internal.Ordinary.Total
open Cardinal EastonBV EastonBV.Name
universe u
variable {V C R g a b x y z : Obj.{u}}
variable {P B : Type (u+1)} [PartialOrder P] [CompleteBooleanAlgebra B]
  {e : Presentation P B} {k : P → Obj.{u}}

open IU1632

def orderGraph (P : Type (u+1)) [PartialOrder P] : Obj.{u} :=
  .mk {s : P × P // s.1 ≤ s.2} fun s => pairSet (Raw.label s.val.1) (Raw.label s.val.2)

theorem raw_order : OrderCode (keys P) (orderGraph P) (@Raw.label P) := by
  refine ⟨(keys_enum _).all,fun p q => ?_⟩
  rw [PSet.mem_def]
  constructor
  · rintro ⟨s,e'⟩
    obtain ⟨ep,eq⟩ := groundPair_inj e'
    have hp : p = s.val.1 := Raw.label_inj _ _ ep
    have hq : q = s.val.2 := Raw.label_inj _ _ eq
    rw [hp,hq]
    exact s.property
  · exact fun h => ⟨⟨(p,q),h⟩,.refl _⟩

theorem raw_tree (e : Presentation P B) (a : Obj.{u}) :
    tree e Raw.label a = readName e a := rfl

theorem raw_expansion (r : Reflects e) (n : Name B) :
    (expansion e Raw.label n).Equiv (encode e n) := by
  induction n with
  | sup I f w ih =>
    apply PSet.Mem.ext
    intro z
    rw [expansion_mem r,encode,PSet.mem_def]
    constructor
    · rintro ⟨i,p,hp,ez⟩
      exact ⟨⟨(i,p),hp⟩,ez.trans (pairSet_congr (ih i) (.refl _))⟩
    · rintro ⟨s,ez⟩
      exact ⟨s.val.1,s.val.2,s.property,ez.trans (pairSet_congr (ih _).symm (.refl _))⟩

theorem Context.raw_range (l : Context V C R g e Raw.label) (c : Collection V) (z : Obj.{u}) :
    z ∈ byNames V C g ↔
      ∃ n : Name B, encode e n ∈ V ∧ z.Equiv (interpret e Raw.label g n) := by
  rw [l.expanded_range c]
  exact exists_congr fun n => and_congr_left' (PSet.Mem.congr_left (raw_expansion l.ref n))

theorem Context.raw_read (l : Context V C R g e Raw.label) (c : Collection V)
    (ha : a ∈ V) (na : IsName C a) :
    encode e (readName e a) ∈ V ∧
      (evalAt C g (encode e (readName e a))).Equiv (evalAt C g a) := by
  have ex := raw_expansion l.ref (readName e a)
  refine ⟨(PSet.Mem.congr_left ex).mp (l.expanded c ha na),?_⟩
  apply (eval_congr _ _ ex.symm).trans
  apply (value_pack l.o l.ref l.gen (principal_split e (readName e a))).symm.trans
  exact (interpret_split _ _ _ _).trans (value_tree l.o l.ref l.gen na)

theorem Context.raw_atoms (l : Context V C R g e Raw.label) (d : DenseImages e)
    {m n : Name B} (hm : encode e m ∈ V) (hn : encode e n ∈ V) :
    (selected e Raw.label g (beq m n) ↔
      (interpret e Raw.label g m).Equiv (interpret e Raw.label g n)) ∧
    (selected e Raw.label g (mem m n) ↔
      interpret e Raw.label g m ∈ interpret e Raw.label g n) :=
  l.mixed_atoms d (.inr ((PSet.Mem.congr_left (raw_expansion l.ref _)).mpr hm))
    (.inr ((PSet.Mem.congr_left (raw_expansion l.ref _)).mpr hn))

end IU1794.Extension.Internal.Ordinary.Total
end
