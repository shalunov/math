import AllNameEdges1794

/-! The literal ground order is coded by k. Convert its set names into
EastonBV.Name with condition-image weights, and serialize the trees back. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension.Internal.Ordinary.Total
open Cardinal EastonBV EastonBV.Name
universe u
variable {V C R g a b x y z : Obj.{u}}
variable {P B : Type (u+1)} [PartialOrder P] [CompleteBooleanAlgebra B]
  {e : Presentation P B} {k : P → Obj.{u}}

structure OrderCode (C R : Obj.{u}) (k : P → Obj.{u}) : Prop where
  carrier : ∀ z, z ∈ C ↔ ∃ p, z.Equiv (k p)
  order : ∀ p q, pairSet (k p) (k q) ∈ R ↔ p ≤ q

theorem OrderCode.inside (o : OrderCode C R k) (p : P) : k p ∈ C :=
  (o.carrier _).mpr ⟨p,.refl _⟩

theorem OrderCode.inj (o : OrderCode C R k) {p q : P} (h : (k p).Equiv (k q)) : p = q := by
  have m := (o.order p p).mpr le_rfl
  exact le_antisymm ((o.order p q).mp ((PSet.Mem.congr_left
    (pairSet_congr (.refl _) h)).mp m)) ((o.order q p).mp
      ((PSet.Mem.congr_left (pairSet_congr h (.refl _))).mp m))

def Reflects (e : Presentation P B) := ∀ p q, e.image p ≤ e.image q → p ≤ q

theorem positive_reflects : Reflects (positive B) := fun _ _ h => h

open IU1637Cohen in
theorem cohen_reflects (κ : Cardinal.{u+1}) : Reflects (regular (Add κ)) := by
  intro p q h
  apply IU1637Cohen.le_def.mpr
  rintro ⟨x,b⟩ hb
  cases b
  · exact (bit_false_iff le_rfl p x).mp (h.trans (bit_false hb))
  · exact (bit_true_iff le_rfl p x).mp (h.trans (bit_true hb))

variable (e k)
def tree : Obj.{u} → Name B :=
  PSet.mem_wf.transGen.fix (C := fun _ => Name B) fun a rec =>
    .sup (Slots k a) (fun s => rec _ s.lt) (fun s => e.image s.cond)

theorem tree_unfold (a : Obj.{u}) : tree e k a =
    Name.sup (Slots k a) (fun s => tree e k s.child) (fun s => e.image s.cond) :=
  WellFounded.fix_eq _ _ _

def pack : Name B → Obj.{u}
  | .sup I f w => .mk {s : I × P // e.image s.2 = w s.1}
      fun s => pairSet (pack (f s.val.1)) (k s.val.2)

def Principal : Name B → Prop
  | .sup I f w => ∀ i : I, (∃ p, e.image p = w i) ∧ Principal (f i)

theorem pack_mem (n : Name B) (z : Obj.{u}) :
    z ∈ pack e k n ↔ ∃ i : n.idx, ∃ p : P, e.image p = n.weight i ∧
      z.Equiv (pairSet (pack e k (n.item i)) (k p)) := by
  cases n with
  | sup I f w =>
    rw [pack,PSet.mem_def]
    exact ⟨fun ⟨s,h⟩ => ⟨_,_,s.property,h⟩,fun ⟨i,p,h,ez⟩ => ⟨⟨(i,p),h⟩,ez⟩⟩

theorem principal_tree (a : Obj.{u}) : Principal e (tree e k a) := by
  induction a using PSet.mem_wf.transGen.induction with
  | h a ih =>
    rw [tree_unfold,Principal]
    exact fun s => ⟨⟨s.cond,rfl⟩,ih _ s.lt⟩

variable {e k}

theorem pack_name (o : OrderCode C R k) (n : Name B) (hn : Principal e n) :
    IsName C (pack e k n) := by
  induction n with
  | sup I f w ih =>
    apply intro_name
    intro z hz
    obtain ⟨i,p,_,ez⟩ := (pack_mem _ _ _ _).mp hz
    rw [Principal] at hn
    exact ⟨_,ih i (hn i).2,_,o.inside p,ez⟩

theorem pack_tree (o : OrderCode C R k) (r : Reflects e) (ha : IsName C a) :
    (pack e k (tree e k a)).Equiv a := by
  induction a using PSet.mem_wf.transGen.induction with
  | h a ih =>
    apply PSet.Mem.ext
    intro z
    rw [tree_unfold,pack_mem]
    constructor
    · rintro ⟨s,p,hp,ez⟩
      have he : e.image p = e.image s.cond := hp
      have eq := le_antisymm (r _ _ he.le) (r _ _ he.ge)
      subst p
      exact (PSet.Mem.congr_left
        (ez.trans (pairSet_congr (ih _ s.lt (child ha s.entry)) (.refl _)))).mpr s.entry
    · intro hz
      obtain ⟨b,_,q,hq,ez⟩ := children ha hz
      obtain ⟨p,ep⟩ := (o.carrier _).mp hq
      have he := ez.trans (pairSet_congr (.refl _) ep)
      obtain ⟨s,hs,es⟩ := Slots.select (k := k) (p := p) ((PSet.Mem.congr_left he).mp hz)
      subst p
      exact ⟨s,_,rfl,he.trans (pairSet_congr (es.trans
        (ih _ s.lt (child ha s.entry)).symm) (.refl _))⟩

end IU1794.Extension.Internal.Ordinary.Total
end
