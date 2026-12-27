import ColumnCodes1794

/-! Two bit tags refer to the same natural place exactly when their old codes are related by an explicitly separated ground relation. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension.Internal.Ordinary.Total
open Cardinal EastonBV EastonBV.Name
universe u
variable {V C R g a b x y z : Obj.{u}}

variable {K M Q J D E F H S T W Y Z i j p q r s t f h : Obj.{u}}

open IU1637Cohen
variable {κ : Cardinal.{u+1}} {O : Obj.{u}} {k : Add κ → Obj.{u}}
  {v : Carrier κ → Obj.{u}} {w : Carrier ℵ₀ × Bool → Obj.{u}}

def nativeBit (p : Carrier ℵ₀ × Bool) : Obj.{u} :=
  pairSet (ordLabel (ℵ₀ : Cardinal.{u+1}).ord p.1) (digit p.2)

def PairedCodes (O D F x y : Obj.{u}) :=
  ∃ i ∈ O, ∃ a ∈ D, ∃ b ∈ D, pairSet x (pairSet i a) ∈ F ∧ pairSet y (pairSet i b) ∈ F

def SamePlace (W : Obj.{u}) (w : Carrier ℵ₀ × Bool → Obj.{u}) :=
  ∀ a b, pairSet (w a) (w b) ∈ W ↔ a.1 = b.1

theorem Ground.column_twins (d : Ground V) (ho : omegaCode ∈ V) :
    ∃ (w : Carrier ℵ₀ × Bool → Obj.{u}), Enumeration omegaCode w ∧ ∃ W ∈ V, SamePlace W w := by
  obtain ⟨D,hd,r,S,hs,pr,F,hf,fn,sur,inj⟩ := d.paired_columns ho
  have n := ordinal_enum (ℵ₀ : Cardinal.{u+1}).ord
  have ins (b : Bool) := (r _).mpr ⟨b,.refl _⟩
  have mem (p : Carrier ℵ₀ × Bool) : nativeBit p ∈ S :=
    (pr _).mpr ⟨_,n.inside p.1,_,ins p.2,.refl _⟩
  choose w hw f using fun p => sur _ (mem p)
  have code : Enumeration omegaCode w := by
    constructor
    · intro x
      constructor
      · intro hx
        obtain ⟨_,hy,e⟩ := (fn.2 _ hx).1
        obtain ⟨_,hi,_,hb,u⟩ := (pr _).mp hy
        obtain ⟨i,ei⟩ := (n.all _).mp hi
        obtain ⟨b,eb⟩ := (r _).mp hb
        exact ⟨(i,b),inj _ (mem (i,b)) _ hx _ (hw (i,b)) ((PSet.Mem.congr_left (pairSet_congr (.refl _)
          (u.trans (pairSet_congr ei eb)))).mp e) (f (i,b))⟩
      · exact fun ⟨i,e⟩ => (PSet.Mem.congr_left e).mpr (hw i)
    · intro a b e
      obtain ⟨ei,eb⟩ := groundPair_inj ((fn.2 _ (hw b)).2 _ (mem a) _ (mem b)
        ((PSet.Mem.congr_left (pairSet_congr e (.refl _))).mp (f a)) (f b))
      exact Prod.ext (n.inj _ _ ei) (digit_inj _ _ eb)
  have fm : Binary V (PairedCodes omegaCode D F) := by unfold Binary PairedCodes;ground_formula
  have ex : Compatible (PairedCodes omegaCode D F) := by
    intro x y z a ex ey t
    simpa only [PairedCodes,PSet.Mem.congr_left (pairSet_congr ex (.refl _)),
      PSet.Mem.congr_left (pairSet_congr ey (.refl _))] using t
  obtain ⟨_,ht,_,u⟩ := d.relation ho ho _ fm ex
  refine ⟨w,code,_,ht,fun a b => (u _ (hw a) _ (hw b)).trans ?_⟩
  constructor
  · rintro ⟨_,hi,_,ha,_,hb,t,s⟩
    have ea := (fn.2 _ (hw a)).2 _ (mem a) _ ((pr _).mpr ⟨_,hi,_,ha,.refl _⟩) (f a) t
    have eb := (fn.2 _ (hw b)).2 _ (mem b) _ ((pr _).mpr ⟨_,hi,_,hb,.refl _⟩) (f b) s
    exact n.inj _ _ ((groundPair_inj ea).1.trans (groundPair_inj eb).1.symm)
  · intro e
    exact ⟨_,n.inside a.1,_,ins a.2,_,ins b.2,f a,by rw [e];exact f b⟩

end IU1794.Extension.Internal.Ordinary.Total
end
