import Edge.Weak
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted LeastPredecessor.Internal
noncomputable section
namespace Edge
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w : N M} {a b c f o : Fn M}
variable {B C X Y Z R P Q T U V W G : Real M}
variable {x y z : Γ → Real M} {p q : Γ → N M}
variable {F H : Real M → Prop}
open Classical Computes
open FirstJump.Minima.Internal IU8114.Finite
set_option maxHeartbeats 2500000
set_option maxRecDepth 3000

variable {D : N M → N M → Real M → Prop} {J : Real M → M.obj}

/-- Witness a stage at the output, writing at least the row number of
bits as well. This makes the intersection require a total computation. -/
def through (e : N M) (P : Real M) (D : N M → N M → Real M → Prop)
    (j t : N M) (V : Real M) :=
  ∃ w, w < t ∧ D j (lo w) (sample (hi w)) ∧
    trial e P (sample (hi w)) (plus j (lo w)) t V

theorem through_stages (e : N M) (p : TLe P X) (a : Stages X D) :
    Stages X (through e P D) := by
  constructor
  · rintro _ _ _ _ h ⟨w,u,v,g⟩
    exact ⟨w,u,v,trialL _ _ _ _ _ _ _ h g⟩
  · rintro _ _ _ h _ ⟨w,u,v,g⟩
    exact ⟨w,tll u h,v,writes.grow g h⟩
  unfold through
  apply checkSome _ ident.right.left
  exact (a.check ident.left.left ident.right.left ident.right.right).both
    (writesPC e ((Digits.fixed p).weave (Digits.word ident.left.right.right)) ident.left.right.left
      (ident.left.left.add ident.right.left) (Digits.word ident.right.right))

theorem through_iff (a : Stages X D) :
    lim (through e P D) V ↔ pull e P (lim D) V := by
  constructor
  · intro h
    have z (i) : ∃ t Y, writes e (join P V) t (S i) Y := by
      obtain ⟨t,w,_,_,q⟩ := h (S i)
      exact ⟨t,_,fun _ l => q _ (tll l (leP _ _))⟩
    obtain ⟨Y,b⟩ := CohenInternal.runs_from_prefixes z
    refine ⟨Y,b,fun j => ?_⟩
    obtain ⟨t,w,_,u,q⟩ := h j
    exact ⟨lo w,a.localAt _ _ _ _ (flip ((writes.unique q b).mono (leQ _ _))) u⟩
  rintro ⟨Y,b,c⟩ j
  obtain ⟨n,g⟩ := c j
  obtain ⟨t,u⟩ := Runs.prefix b (plus j n)
  let w := cp n (Cyl Y (plus j n))
  refine ⟨plus (S w) t,w,tll (next _) (leP _ _),?_⟩
  have v := sample_agrees Y (plus j n)
  simp only [w,lo_cp,hi_cp]
  exact ⟨a.localAt _ _ _ _ (v.mono (leQ _ _)) g,(u.change v).grow (leQ _ _)⟩

def underCap (e : N M) (P : Real M) (k : N M) (D : N M → N M → Real M → Prop)
    (j t : N M) (Y : Real M) :=
  j ≤ t ∧ ¬cross e P k j Y ∧ D j t Y

theorem underCap_stages (e k : N M) (p : TLe P X) (a : Stages X D) :
    Stages X (underCap e P k D) := by
  have g := raiseStages p (cross_stages e P)
  constructor
  · rintro j t V W h ⟨l,c,b⟩
    exact ⟨l,fun v => c (g.localAt _ _ _ _ (flip (h.mono l)) v),a.localAt _ _ _ _ h b⟩
  · rintro j t s h V ⟨l,c,b⟩
    exact ⟨ll l h,c,a.grow _ _ _ h V b⟩
  exact (Check.le ident.left ident.right.left).both
    ((g.check (kon k) ident.left ident.right.right).neg.both
      (a.check ident.left ident.right.left ident.right.right))

theorem underCap_iff (a : Stages X D) :
    lim (underCap e P k D) Y ↔ bounded e P k Y ∧ lim D Y := by
  constructor
  · intro h
    constructor
    · intro n t l v
      obtain ⟨_,_,g,_⟩ := h t
      exact g ⟨n,ltS.mpr l,v⟩
    intro j
    obtain ⟨t,_,_,g⟩ := h j
    exact ⟨t,g⟩
  rintro ⟨z,h⟩ j
  obtain ⟨t,g⟩ := h j
  exact ⟨plus j t,leP _ _,fun ⟨n,l,v⟩ => z n j (ltS.mp l) v,
    a.grow _ _ _ (leQ _ _) _ g⟩

theorem weak_output (ad : AD M) (v : Weak X V) (p : TLe P X) (l : TLe R (join P V))
    (r : MartinLof P R) : Weak X R := by
  obtain ⟨e,u⟩ := program_of_le l
  obtain ⟨k,b⟩ := random_bounded e r
  intro D a g h
  have c := underCap_stages e k p a
  apply v _ (through_stages e p c)
  · intro i
    apply (pull_null ad e P k (limR a) g i).sub
    intro Z w
    obtain ⟨Y,y,t⟩ := (through_iff c).mp w
    exact ⟨Y,y,(underCap_iff a).mp t⟩
  exact (through_iff c).mpr ⟨R,u,(underCap_iff a).mpr ⟨b,h⟩⟩

/-- Every actual root avoids every uniformly presented null Gδ relative
to the input, without an equality of the two root names. -/
theorem actual_weak (ad : AD M) (h : Directed.High J P C) (l : TLe C X)
    (r : Directed.Root J P X R) : Weak X R := by
  obtain ⟨V,v,c⟩ := h.2 X l
  have g := ((degree_eq _ _).mp (r.2.symm.trans c)).1
  exact weak_output ad (jump_weak ad v) (h.1.trans l) ((join_r _ _).trans g) r.1

end Edge
