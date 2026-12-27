import HereditaryExpansion1794

/-! Identify each edge of the ground expansion graph with the serialized
Boolean tree. This discharges support for every ordinary input name. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension.Internal.Ordinary.Total
open Cardinal EastonBV EastonBV.Name
universe u
variable {V C R g a b x y z : Obj.{u}}
variable {P B : Type (u+1)} [PartialOrder P] [CompleteBooleanAlgebra B]
  {e : Presentation P B} {k : P → Obj.{u}}

variable {F : Obj.{u}}

def expansion (e : Presentation P B) (k : P → Obj.{u}) (n : Name B) :=
  pack e k (splitWeights e n)

theorem expansion_mem (r : Reflects e) (k : P → Obj.{u}) (n : Name B) (z : Obj.{u}) :
    z ∈ expansion e k n ↔ ∃ i : n.idx, ∃ p : P, e.image p ≤ n.weight i ∧
      z.Equiv (pairSet (expansion e k (n.item i)) (k p)) := by
  cases n with
  | sup I f w =>
    rw [expansion,splitWeights,pack_mem]
    constructor
    · rintro ⟨s,p,hp,ez⟩
      have eq : p = s.val.2 := le_antisymm (r _ _ hp.le) (r _ _ hp.ge)
      exact ⟨s.val.1,s.val.2,s.property,eq ▸ ez⟩
    · exact fun ⟨i,p,h,ez⟩ => ⟨⟨(i,p),h⟩,p,rfl,ez⟩

theorem Record.agree (o : OrderCode C R k) (r : Reflects e) (h : Record C R F)
    (he : pairSet a y ∈ F) : (expansion e k (tree e k a)).Equiv y := by
  induction a using PSet.mem_wf.transGen.induction generalizing y with
  | h a ih =>
    have hn := h.node he
    apply PSet.Mem.ext
    intro z
    rw [tree_unfold,expansion_mem r]
    constructor
    · rintro ⟨s,p,le,ez⟩
      obtain ⟨_,ht,hx,_⟩ := both s.child (k s.cond)
      obtain ⟨_,hw,_,_,_,_,ew,f⟩ := hn.2 _ s.entry _ ht _ hx _ (o.inside s.cond)
        (.refl _) _ (o.inside p) ((o.order _ _).mpr (r _ _ le))
      exact (PSet.Mem.congr_left ((ez.trans (pairSet_congr
        (ih _ s.lt f) (.refl _))).trans ew.symm)).mpr hw
    · intro hz
      obtain ⟨_,_,t,_,p,hp,ez,u,hu,_,_,x,_,q,hq,eu,le,f⟩ := hn.1 _ hz
      obtain ⟨i,ei⟩ := (o.carrier _).mp hp
      obtain ⟨j,ej⟩ := (o.carrier _).mp hq
      have hx := (PSet.Mem.congr_left (eu.trans (pairSet_congr (.refl _) ej))).mp hu
      obtain ⟨s,hs,es⟩ := Slots.select (k := k) (p := j) hx
      have ij := (o.order i j).mp ((PSet.Mem.congr_left (pairSet_congr ei ej)).mp le)
      have f' := (PSet.Mem.congr_left (pairSet_congr es (.refl _))).mp f
      refine ⟨s,i,?_,ez.trans (pairSet_congr (ih _ s.lt f').symm ei)⟩
      change e.image i ≤ e.image s.cond
      rw [hs]
      exact e.mono ij

theorem Context.expanded (l : Context V C R g e k) (c : Collection V)
    (ha : a ∈ V) (na : IsName C a) : expansion e k (tree e k a) ∈ V := by
  obtain ⟨F,hf,m,w,hw,_,ht,_,hy,ew⟩ := expansion_record l.d c l.c l.r ha na
  exact (PSet.Mem.congr_left (m.agree l.o l.ref ((PSet.Mem.congr_left ew).mp hw))).mpr
    (l.d.trans (l.d.trans (l.d.trans hf hw) ht) hy)

theorem Context.expanded_range (l : Context V C R g e k) (c : Collection V)
    (z : Obj.{u}) : z ∈ byNames V C g ↔
      ∃ n : Name B, expansion e k n ∈ V ∧ z.Equiv (interpret e k g n) := by
  constructor
  · intro hz
    obtain ⟨a,ha,na,ez⟩ := in_extension.mp hz
    exact ⟨_,l.expanded c ha na,ez.trans (value_tree l.o l.ref l.gen na).symm⟩
  · rintro ⟨n,hn,ez⟩
    exact (full_range l.o l.ref l.gen _).mpr ⟨_,⟨principal_split _ _,hn⟩,
      ez.trans (interpret_split _ _ _ _).symm⟩

end IU1794.Extension.Internal.Ordinary.Total
end
