import JointLadders

/-! Build the right inverse itself from unions of the selected ladders, uniformly on the whole ground collection. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 4500000
noncomputable section
universe u
namespace ClosedSites.Shared
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative ClosedSites.Model
open scoped Classical
variable {M D L V S T E J a b i j k r x y z f g X Y n t I U F R : ZFSet.{u}} {δ : Ordinal.{u}}
open MixedBV.Ground.Relative.Native MixedBV.Ground.Relative.Native.Signed
open MixedBV.Ground.Relative.Native.Signed.Fusion
open Ordinal Order
local notation "Ω" => ord ω
variable {α β : Ordinal.{u}}


variable {A K B c p H Z : ZFSet.{u}} {C : Set (Set.Iic δ)}

def Occurs (c B K y : ZFSet.{u}) :=
  ∃ p ∈ c, ∃ f ∈ B, pair (pair c p) f ∈ K ∧ ImageOn f y

def sectionGraph (D I A B K : ZFSet.{u}) :=
  pairSep (fun c s => ∀ y ∈ D, y ∈ s ↔ Occurs c B K y) A I

theorem LadderGraph.section_mem (t : LadderGraph M D A B K) (W : Space M) (hm : D ∈ M)
    (hw : Ω ∈ M) (am : A ∈ M) (im : I ∈ M) : sectionGraph D I A B K ∈ M := by
  have v := ((two hm t.pool.1).cons t.mem).cons hw
  exact relation W am im v _
    (Test.every W (parameter v 2).up.up
      ((Test.mem Slot.new Slot.new.up).iff
        (Test.someIn W Slot.new.up.up (Test.someIn W (parameter v 3).up.up.up.up
          ((doubleEdge W Slot.new.up.up.up.up Slot.new.up Slot.new
            (parameter v 1).up.up.up.up.up).and
            (Test.someIn W (parameter v 0).up.up.up.up.up
              (Test.edge W Slot.new Slot.new.up.up.up Slot.new.up)))))))

theorem LadderGraph.occurs_iff (t : LadderGraph M (ord δ) A B K)
    {F : System C} (r : ReadsRows K F) (yd : y ∈ ord δ) :
    Occurs (closedSet C) B K y ↔ y ∈ siteSet (unionSites F) := by
  rw [rung_iff,and_iff_right yd]
  constructor
  · rintro ⟨p,pc,f,_,e,h⟩
    obtain ⟨q,rfl⟩ := ZFSet.mem_range.mp pc
    let pt : Tip C := ⟨q.val,q.property,isolated_row q.val (t.exactAt _ _ _ e).2.2.2⟩
    obtain ⟨g,eg,ran,_⟩ := r pt
    obtain rfl := t.single _ _ _ e eg
    exact ⟨_,ZFSet.mem_range.mpr ⟨pt,rfl⟩,(ran y).mpr h⟩
  rintro ⟨z,hz,hy⟩
  obtain ⟨pt,rfl⟩ := ZFSet.mem_range.mp hz
  obtain ⟨f,e,ran,_⟩ := r pt
  obtain ⟨_,pc,fb,_⟩ := t.exactAt _ _ _ e
  exact ⟨_,pc,f,fb,e,(ran y).mp hy⟩

theorem LadderGraph.section_iff (t : LadderGraph M (ord δ) A B K)
    {F : System C} (r : ReadsRows K F) (ca : closedSet C ∈ A)
    (pow : Relative.Pow M (ord δ) I) (si : siteSet (unionSites F) ∈ I) (s : ZFSet.{u}) :
    pair (closedSet C) s ∈ sectionGraph (ord δ) I A B K ↔ s = siteSet (unionSites F) := by
  constructor
  · intro e
    obtain ⟨_,hs,h⟩ := rel_pair.mp e
    ext y
    by_cases yd : y ∈ ord δ
    · exact (h _ yd).trans (t.occurs_iff r yd)
    exact iff_of_false (fun k => yd (((pow.2 _).mp hs).2 k)) (fun k => yd (sites_inside _ k))
  rintro rfl
  exact rel_pair.mpr ⟨ca,si,fun _ h => (t.occurs_iff r h).symm⟩

structure JointGround (M D I A R H B K : ZFSet.{u}) : Prop where
  maps : GroundMaps M D I A R H
  graph : LadderGraph M D A B K
  inverse : H = sectionGraph D I A B K
  rows : ∀ c ∈ A, ∃ F : System (Points D.rank c),
    CodedSystem M F ∧ ReadsRows K F ∧ pair c (siteSet (unionSites F)) ∈ H

theorem joint_ground (hyp : Hyp M (ord δ) L)
    (d : Data M (ord δ) L V T E J X Y) (m : GroundMaps M (ord δ) I A R Z) :
    ∃ H B K, JointGround M (ord δ) I A R H B K := by
  have W := d.space
  have hw := code_mem W d.dom (width hyp d.scale)
  obtain ⟨B,K,t⟩ := joint_ladders W hyp d.scale m.codomain (fun c ca => (m.closed c).mp ca)
  let H := sectionGraph (ord δ) I A B K
  have hm := t.section_mem W d.dom hw m.codomain m.choices.1
  have per (c) (ca : c ∈ A) : ∃ F : System (Points δ c),
      CodedSystem M F ∧ ReadsRows K F ∧
      (∀ s, pair c s ∈ H ↔ s = siteSet (unionSites F)) ∧
      pair (siteSet (unionSites F)) c ∈ R := by
    have h := (m.closed c).mp ca
    have eq := encode_points h.2.1
    have hc : GroundClosed M (Points δ c) := ground_code.mpr (eq.symm ▸ h)
    have ca' : closedSet (Points δ c) ∈ A := eq.symm ▸ ca
    obtain ⟨F,sys,r⟩ := t.system W d.dom hw hc ca'
    let S := from_ladders W d.dom F sys.1
    have si := (m.choices.2 _).mpr S.property
    refine ⟨F,sys,r,?_,(m.read S c).mpr ?_⟩
    · intro s
      have e := t.section_iff r ca' m.choices si s
      rw [eq] at e
      exact e
    have hit : accumulation (decode S) = Points δ c :=
      (congrArg accumulation (decoded_union W d.dom F sys.1)).trans
        (reconstruct (admissible W hw hc) F)
    exact (congrArg closedSet hit).trans eq
  refine ⟨H,B,K,⟨m.choices,m.codomain,m.closed,m.map_mem,m.surjection,m.spec,
    hm,⟨rel_sub,?_⟩,?_⟩,t,rfl,?_⟩
  · intro c ca
    obtain ⟨F,_,_,eq,_⟩ := per c ca
    exact ⟨_,(eq _).mpr rfl,fun _ k => (eq _).mp k⟩
  · intro c s e
    obtain ⟨F,_,_,eq,r⟩ := per c (rel_pair.mp e).1
    rwa [(eq s).mp e]
  · rw [show (ord δ).rank = δ from ord_unique (rank_code (ordinal_code _))]
    intro c ca
    obtain ⟨F,sys,r,eq,_⟩ := per c ca
    exact ⟨F,sys,r,(eq _).mpr rfl⟩

end ClosedSites.Shared
end
