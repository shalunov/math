import Inverse.Homeomorphism
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted
noncomputable section
namespace Inverse
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w : N M} {a b c f o : Fn M}
variable {B C X Y Z R P Q T U V W G : Real M}
variable {x y z : Γ → Real M} {p q : Γ → N M}
open Classical Computes
set_option maxHeartbeats 720000
set_option maxRecDepth 1100

variable {F : N M → Real M → Prop} {r : Γ → N M}

def OpenSeq (F : N M → Real M → Prop) :=
  ∀ i x, F i x → ∃ n, ∀ y, Agree x y n → F i y

def decideWord (F : N M → Real M → Prop) (i w v : N M) :=
  S i ≤ lo v ∧ lo w ≤ lo v ∧ InCyl (sample v) w ∧
  ((∀ x, InCyl x v → F i x) ∨ (∀ x, InCyl x v → ¬F i x))

theorem decideD (d : ChoiceDef M F) (a : Num A p) (b : Num A q) (c : Num A r) :
    D A (fun z => decideWord F (p z) (q z) (r z)) := by
  apply (a.s.le c.lo).and
  apply (b.lo.le c.lo).and
  apply (inCylD (sampleD c) b).and
  let x := RV.view (V.last A)
  exact (D.allR ((inCylD x c.up).imp (d a.up x))).or
    (D.allR ((inCylD x c.up).imp (d a.up x).neg))

def nextWord (F : N M → Real M → Prop) (i w : N M) := minim (decideWord F i w)

theorem decideStep (d : ChoiceDef M F) : Step (nextWord F) :=
  fun i w => minD 
    (decideD d i.up w.up (Num.norm (V.last _)))

theorem decide_spec (d : ChoiceDef M F) (a : OpenSeq F) (i w : N M) :
    decideWord F i w (nextWord F i w) := by
  apply (min_spec (P:=decideWord F i w)
    (fun v => decideD d (Num.const _) (Num.const _) v) ?_).1
  by_cases h : ∃ x, InCyl x w ∧ F i x
  · obtain ⟨x,l,v⟩ := h
    obtain ⟨n,u⟩ := a i x v
    let k := plus (plus (S i) (lo w)) n
    have t : lo w ≤ k := ll (leQ _ _) (leP _ _)
    refine ⟨Cyl x k,?_,?_,l.transfer ((agreeCyl (sample_mem _)).mono t),
      .inl (fun _ g => u _ ((agreeCyl g).mono (leQ _ _)))⟩
    · rw [Cyl,lo_tab]; exact ll (leP _ _) (leP _ _)
    rw [Cyl,lo_tab]; exact t
  let k := plus (S i) (lo w)
  have t : lo w ≤ k := leQ _ _
  refine ⟨Cyl (sample w) k,?_,?_,(sample_mem _).transfer ((agreeCyl (sample_mem _)).mono t),
    .inr (fun x g y => h ⟨x,(sample_mem _).transfer ((agreeCyl g).mono t),y⟩)⟩
  · rw [Cyl,lo_tab]; exact leP _ _
  rw [Cyl,lo_tab]; exact t

def chainAt (F : N M → Real M → Prop) := iter 0 (nextWord F)

theorem chainIn (d : ChoiceDef M F) : Inside (chainAt F) :=
  graph_exists (Num.iter (s:=fun _ => nextWord F) (Num.const 0) (Num.norm (V.root M))
    (decideStep d (Num.norm (V.last _)).up (Num.norm (V.last _))))

theorem chainSpec (d : ChoiceDef M F) (a : OpenSeq F) (i : N M) :
    decideWord F i (chainAt F i) (chainAt F (S i)) := by
  rw [chainAt,iter_succ _ (decideStep d)]
  exact decide_spec d a _ _

theorem chainLater (d : ChoiceDef M F) (a : OpenSeq F) (p : i ≤ j) :
    lo (chainAt F i) ≤ lo (chainAt F j) ∧ InCyl (sample (chainAt F j)) (chainAt F i) := by
  obtain ⟨m,rfl⟩ := apart p
  let l := chainAt F i
  apply D.ind (r:=fun n => lo l ≤ lo (chainAt F (plus i n)) ∧
    InCyl (sample (chainAt F (plus i n))) l) _ _ _ m
  · let t := (FnV.fixed (chainIn d)).call ((Num.const i).add (Num.norm (V.root M)))
    exact ((Num.const _).le t.lo).and (inCylD (sampleD t) (Num.const _))
  · rw [p0]; exact ⟨refl _,sample_mem _⟩
  intro n u
  rw [ps]
  have v := chainSpec d a (plus i n)
  exact ⟨ll u.1 v.2.1,u.2.transfer (((sample_mem _).same v.2.2.1).mono u.1)⟩

theorem fusion (d : ChoiceDef M F) (a : OpenSeq F) :
    ∃ X, ∀ i, F i X ∨ ∃ n, ∀ Y, Agree X Y n → ¬F i Y := by
  let u := fun i => bit (sample (chainAt F (S i))) i
  let n := Num.norm (V.root M)
  have v : Inside u := graph_exists (bitD (sampleD ((FnV.fixed (chainIn d)).call n.s)) n)
  have w (i) : InCyl (tape u) (chainAt F i) := by
    intro k l
    rw [v.bit_tape]
    dsimp only [u]
    rw [bit_bool]
    rcases total i (S k) with e|e
    · exact (chainLater d a e).2 _ l
    have t := (chainLater d a (le_of_lt e)).2
    have r := ((sample_mem _).same t) k (Sle.mp (chainSpec d a k).1)
    exact r.trans (sample_mem _ _ l)
  refine ⟨tape u,fun i => ?_⟩
  rcases (chainSpec d a i).2.2.2 with h|h
  · exact .inl (h _ (w _))
  exact .inr ⟨_,fun Y v => h Y ((w _).transfer v)⟩

end Inverse
