import MartinLR.Transfer.First
import MartinLR.Transfer.Inverse
import MartinLR.Transfer.Tails

/-! Common input for the second minimization, at the oracle d already fixed.
The program for the joint graph may depend on that oracle. No new cone
base, sign schedule, or choice of an attaining tape precedes the minimum. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
open FirstJump.AttainmentInternal FirstJump.Minima.Internal
open RR.Internal (Positive bounded_stage)
open Computes


namespace Pool
variable {o : BitOrder M} {d r t z : Real M}
  {K : Real M → Real M → Prop} {F : Real M → Real M → Real M → Prop}

def GraphClass (d : Real M) (F : Real M → Real M → Real M → Prop) :=
  JointClass d (fun r w => F r (evenPart w) (oddPart w))

def Pull (K : Real M → Real M → Prop) (F : Real M → Real M → Real M → Prop)
    (z r : Real M) := ∃ y, K r y ∧ F r z y

theorem pull_class (k : JointClass d K) (f : GraphClass d F) : JointClass d (Pull K F) := by
  unfold JointClass at k
  unfold GraphClass JointClass at f
  let v := PathClass.Map.input d
  have u := k.pre (v.left.right.pair v.right)
  have g := f.pre (v.left.right.pair (v.left.left.pair v.right))
  have h := (u.inter g).proj
  unfold JointClass Pull
  simpa only [even_join,odd_join] using h

theorem pull_sections (k : JointClass d K) (f : GraphClass d F) (z : Real M) :
    PathClass (join d z) (Pull K F z) :=
  section_class (pull_class k f) z

def StrictAtRandom (o : BitOrder M) (d : Real M) (F : Real M → Real M → Prop) :=
  ∀ a b y t, MartinLof d b → MartinLof d t → o.Earlier a b → F a y → F b t → o.Earlier y t

theorem section_input (f : GraphClass d F) (best : o.Minimum (K r) t)
    (rt : MartinLof (join d r) t) (strict : StrictAtRandom o (join d r) (F r))
    (cost : ∃ c, Inverse.Cost (F r) c) :
    ∃ w, o.Minimum (fun z => Pull K F z r) w ∧ MartinLof (join d r) w ∧ F r w t := by
  obtain ⟨_,p⟩ := cost
  have g := section_class (S:=fun r w => F r (evenPart w) (oddPart w)) f r
  obtain ⟨w,j,u⟩ := Inverse.random_preimage g p rt
  refine ⟨w,⟨⟨t,best.1,j⟩,?_⟩,u,j⟩
  rintro s ⟨y,b,l⟩ h
  exact best.2 _ b (strict _ _ _ _ u rt h l j)

theorem second_minimization (o : BitOrder M)
    (k : JointClass d K) (f : GraphClass d F) (e : ∃ r, Domain K r)
    (sections : ∀ r, Domain K r → MartinLof d r ∧
      ∃ t, o.Minimum (K r) t ∧ MartinLof (join d r) t)
    (order : ∀ r, Domain K r → StrictAtRandom o (join d r) (F r))
    (price : ∀ r, Domain K r → ∃ c, Inverse.Cost (F r) c) :
    ∃ z, o.Minimum (Domain (Pull K F)) z ∧ MartinLof d z ∧
      PathClass (join d z) (Pull K F z) ∧ Positive (Pull K F z) ∧
      ∀ r, Pull K F z r → MartinLof (join d z) r ∧ MartinLof (join d r) z ∧
        ∃ t, o.Minimum (K r) t ∧ MartinLof (join d r) t ∧ F r z t := by
  have q := domain_class (pull_class k f)
  have sec (r) (v : Domain K r) :
      ∃ w, o.Minimum (fun z => Pull K F z r) w ∧ MartinLof (join d r) w ∧
        ∃ t, o.Minimum (K r) t ∧ MartinLof (join d r) t ∧ F r w t := by
    obtain ⟨t,b,u⟩ := (sections r v).2
    obtain ⟨w,g,j,y⟩ := section_input f b u (order r v) (price r v)
    exact ⟨w,g,j,t,b,u,y⟩
  obtain ⟨r,v⟩ := e
  obtain ⟨w,g,_⟩ := sec r v
  obtain ⟨z,b⟩ := o.minimum_exists q.region q.closed ⟨w,r,g.1⟩
  have all (r) (h : Pull K F z r) :
      MartinLof (join d z) r ∧ MartinLof (join d r) z ∧
        ∃ t, o.Minimum (K r) t ∧ MartinLof (join d r) t ∧ F r z t := by
    have a : Domain K r := by obtain ⟨y,t,_⟩ := h; exact ⟨y,t⟩
    have l : o.Minimum (fun z => Pull K F z r) z :=
      ⟨h,fun y j => b.2 y ⟨r,j⟩⟩
    obtain ⟨s,p,u,x⟩ := sec r a
    have eq := p.unique l
    subst s
    exact ⟨swap_random (sections r a).1 u,u,x⟩
  obtain ⟨s,h⟩ := b.1
  have c := pull_sections k f z
  have p := all s h
  exact ⟨z,b,random_lower (join_l _ _) p.2.1,c,c.positive h p.1,all⟩

/-- At a fixed common input the predictors are allowed arbitrary internal
tables. Remove their entire exceptional set and a second null set
simultaneously, preserving strict positive outer measure. -/
theorem positive_clean (ad : AD M) {A B : Real M → Prop} (a : Positive A)
    (b : ∀ j, Thin B j) (p q : Real M) :
    Positive (fun r => A r ∧ ¬B r ∧ ¬Prediction.Exceptional p q r) := by
  obtain ⟨j,h⟩ := a
  refine ⟨S j,fun f => h ?_⟩
  have t := (b (S (S j))).either (Prediction.exceptional_null ad p q (S (S j)))
  apply (f.either t).sub
  intro v l
  by_cases u : B v
  · exact .inr (.inl u)
  by_cases m : Prediction.Exceptional p q v
  · exact .inr (.inr m)
  exact .inl ⟨l,u,m⟩

end Pool
end MartinLR.Transfer

