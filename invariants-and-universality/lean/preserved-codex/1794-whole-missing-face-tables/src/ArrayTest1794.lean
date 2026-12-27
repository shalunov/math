import ReadTuples1794

/-! An internal bounded test for evaluation of an arbitrary array on the interpreted index tuples. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension.Internal.Ordinary.Total
open Cardinal EastonBV EastonBV.Name
universe u
variable {V C R g a b x y z : Obj.{u}}

variable {K M Q J D E F H S T W Y Z i j p q r s t f h : Obj.{u}}

variable {P B : Type (u+1)} [PartialOrder P] [CompleteBooleanAlgebra B]
  {e : Presentation P B} {k : P → Obj.{u}}

def Unpack (z : Obj.{u}) (f : Obj.{u} → Obj.{u} → Prop) :=
  ∃ u ∈ z, ∃ x ∈ u, ∃ y ∈ u, z.Equiv (pairSet x y) ∧ f x y

def BindValue (F x : Obj.{u}) (f : Obj.{u} → Prop) :=
  ∃ z ∈ F, ∃ u ∈ z, ∃ y ∈ u, z.Equiv (pairSet x y) ∧ f y

theorem bind_iff (f : Obj.{u} → Prop) :
    BindValue F x f ↔ ∃ y, pairSet x y ∈ F ∧ f y := by
  constructor
  · rintro ⟨_,hz,_,_,_,_,e',h⟩
    exact ⟨_,(PSet.Mem.congr_left e').mp hz,h⟩
  · rintro ⟨y,hy,h⟩
    obtain ⟨_,hu,_,h₂⟩ := both x y
    exact ⟨_,hy,_,hu,_,h₂,.refl _,h⟩

def Evaluate (W F H z : Obj.{u}) :=
  Unpack z fun r y => Unpack r fun i t =>
    BindValue W i fun D => BindValue F t fun x => BindValue H y fun b => pairSet x b ∈ D

theorem eval_iff :
    Evaluate W F H (tag3 i t y) ↔
      ∃ D, pairSet i D ∈ W ∧ ∃ x, pairSet t x ∈ F ∧ ∃ b, pairSet y b ∈ H ∧ pairSet x b ∈ D := by
  unfold Evaluate Unpack
  simp only [bind_iff]
  constructor
  · rintro ⟨_,_,_,_,_,_,u,_,_,_,_,_,_,v,_,a,_,b,_,c,r⟩
    obtain ⟨e',ey⟩ := groundPair_inj u
    obtain ⟨ei,et⟩ := groundPair_inj (e'.trans v)
    exact ⟨_,(PSet.Mem.congr_left (pairSet_congr ei (.refl _))).mpr a,
      _,(PSet.Mem.congr_left (pairSet_congr et (.refl _))).mpr b,
      _,(PSet.Mem.congr_left (pairSet_congr ey (.refl _))).mpr c,r⟩
  · intro h
    obtain ⟨_,hu,h₁,h₂⟩ := both (pairSet i t) y
    obtain ⟨_,hv,h₃,h₄⟩ := both i t
    exact ⟨_,hu,_,h₁,_,h₂,.refl _,_,hv,_,h₃,_,h₄,.refl _,h⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem Bound.evalTest (l : Bound V C R g e k T S) :
    Test V C g T k (fun v => Evaluate (v 1) (v 2) (v 3) (v 0)) :=
  l.someTest 0 4 (l.someTest 4 5 (l.someTest 4 6 (l.andTest (l.pairTest 0 5 6)
  (l.someTest 5 7 (l.someTest 7 8 (l.someTest 7 9 (l.andTest (l.pairTest 5 8 9)
  (l.someTest 1 10 (l.someTest 10 11 (l.someTest 11 12 (l.andTest (l.pairTest 10 8 12)
  (l.someTest 2 13 (l.someTest 13 14 (l.someTest 14 15 (l.andTest (l.pairTest 13 9 15)
  (l.someTest 3 16 (l.someTest 16 17 (l.someTest 17 18 (l.andTest (l.pairTest 16 6 18)
  (l.edgeTest 12 15 18))))))))))))))))))))

theorem fn_output (h : SetFunction a b F) (e' : pairSet x y ∈ F) : y ∈ b := by
  obtain ⟨_,_,_,hy,r⟩ := h.1 _ e'
  exact (PSet.Mem.congr_left (groundPair_inj r).2).mpr hy

end IU1794.Extension.Internal.Ordinary.Total
end
