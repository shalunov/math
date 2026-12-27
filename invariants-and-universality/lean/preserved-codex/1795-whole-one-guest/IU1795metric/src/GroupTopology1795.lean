import Neighborhoods1795

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Ordinary.Fourth
open IU1795.Ordinary.Transport
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632 IU1794 IU1794.Extension
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary
open IU1795.Ordinary.Normalize IU1795.Ordinary.Weight IU1795.Ordinary.Canonical
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}} {G : Generic M B}
  {κ θ : Cardinal.{u}} {V O K Θ J Y Rl : S.{u}}
  {m : Interpretation G κ θ} {c : Frame V m}
  {A : Type (u+2)} {R : Env B → A → Prop} {x y z : A → S.{u}}
  {H : Hosts V} {C : Coding V O K Rl} {N : Clock O}
variable {W U₀ P₀ A₀ D₀ E₀ I₀ s d a b f v w r t n i g j h bank : S.{u}}
open InvariantsUniversality.Omission
open scoped BigOperators


variable {U P A₁ I δ Z e o : S.{u}} {α : Type (u+2)} [AddCommGroup α]
    {μ : AddGroupNorm α}

variable (p : Evaluation V N U P e A₁ I Z δ μ)

def tuple (U e A₁ I o Z δ : S.{u}) : Weight.Raw :=
  ⟨U,e,A₁,I,o,pairSet δ Z⟩

theorem sound (c : Frame V m) (top : Top p o) :
    (tuple U e A₁ I o Z δ).Sound V := by
  have subU (q) (h : q ∈ o) := ((top.2 _).mp h).2.1
  have nb (q) (h : q ∈ o) := ((top.2 _).mp h).2.2
  refine ⟨p.space,p.unit,p.plus,p.minus,top.1,c.pair p.distance p.values,
    ⟨P,p.square,p.pairs,p.sum⟩,p.neg,?_,?_,?_,?_,subU,?_,?_,?_,?_,?_,?_,?_⟩
  · exact fun x hx => (sumIff p p.unit hx hx).mpr (by rw [p.zero,zero_add])
  · exact fun x hx => (sumIff p hx p.unit hx).mpr (by rw [p.zero,add_zero])
  · intro a b t
    obtain ⟨x,y⟩ := typed p.neg t
    exact ⟨(sumIff p x y p.unit).mpr (by rw [p.inverse _ _ t,p.zero,add_neg_cancel]),
      (sumIff p y x p.unit).mpr (by rw [p.inverse _ _ t,p.zero,neg_add_cancel])⟩
  · intro x y z a b u l r
    obtain ⟨hx,_,ha⟩ := sumTyped p l
    obtain ⟨_,hz,hb⟩ := sumTyped p r
    have eq : p.val a + p.val z = p.val x + p.val b := by
      rw [p.addition _ _ _ l,p.addition _ _ _ r,add_assoc]
    exact ⟨fun h => (sumIff p hx hb (sumTyped p h).2.2).mpr ((p.addition _ _ _ h).trans eq),
      fun h => (sumIff p ha hz (sumTyped p h).2.2).mpr ((p.addition _ _ _ h).trans eq.symm)⟩
  · exact (top.2 _).mpr ⟨p.space,fun _ h => h,
      fun _ _ => ⟨1,one_pos,fun _ h _ => h⟩⟩
  · obtain ⟨s,hs,t⟩ := separate c p.space (fun x => ¬x.Equiv x) ((var c).eq (var c)).neg
    have no (x) (hx : x ∈ s) := ((t x).mp hx).2 (.refl _)
    exact ⟨_,(top.2 s).mpr ⟨hs,fun _ h => (no _ h).elim,fun _ h => (no _ h).elim⟩,no⟩
  · intro s t hs ht
    obtain ⟨q,hq,u⟩ := separate c (c.down top.1 hs) (fun x => x ∈ t)
      ((var c).mem (con c (c.down top.1 ht)))
    refine ⟨_,(top.2 q).mpr ⟨hq,fun _ h => subU _ hs _ ((u _).mp h).1,?_⟩,u⟩
    intro x hx
    obtain ⟨i,hi,r⟩ := nb _ hs x ((u x).mp hx).1
    obtain ⟨j,hj,w⟩ := nb _ ht x ((u x).mp hx).2
    exact ⟨_,lt_min hi hj,fun y hy b => (u y).mpr
      ⟨r y hy (lt_min_iff.mp b).1,w y hy (lt_min_iff.mp b).2⟩⟩
  · intro f hf h
    obtain ⟨q,hq,u⟩ := separate c p.space (fun x => ∃ t ∈ f, x ∈ t)
      ((con c hf).some ((var c).wk.mem (var c)))
    have eq (x) := (u x).trans (and_iff_right_of_imp
      fun ⟨_,a,w⟩ => subU _ (h _ a) _ w)
    refine ⟨_,(top.2 q).mpr ⟨hq,fun _ t => ((u _).mp t).1,?_⟩,eq⟩
    intro x hx
    obtain ⟨t,ht,l⟩ := (eq _).mp hx
    obtain ⟨ε,pos,r⟩ := nb _ (h _ ht) x l
    exact ⟨_,pos,fun y hy a => (eq _).mpr ⟨_,ht,r _ hy a⟩⟩
  · intro a b ha hb ne
    have pos := half_pos (gapPos p ha hb ne)
    obtain ⟨s,hs,x,u⟩ := smallerBall p c top ha pos
    obtain ⟨t,ht,y,v⟩ := smallerBall p c top hb pos
    refine ⟨_,hs,_,ht,x,y,fun z hz h => ?_⟩
    have q := (v z h).2
    rw [gapSwap] at q
    linarith [(u z hz).2,gapTriangle p a z b]
  · intro a b z q mul h hz
    obtain ⟨ε,pos,r⟩ := nb _ h z hz
    obtain ⟨ha,hb,_⟩ := sumTyped p mul
    obtain ⟨s,hs,x,u⟩ := smallerBall p c top ha (half_pos pos)
    obtain ⟨t,ht,y,v⟩ := smallerBall p c top hb (half_pos pos)
    refine ⟨_,hs,_,ht,x,y,fun i hi j hj d e => r d (sumTyped p e).2.2 ?_⟩
    have l : gap p z d ≤ gap p a i + gap p b j := by
      unfold gap
      rw [p.addition _ _ _ mul,p.addition _ _ _ e,add_sub_add_comm]
      exact map_add_le_add _ _ _
    linarith [(u i hi).2,(v j hj).2]
  intro a b s e h hb
  obtain ⟨ε,pos,r⟩ := nb _ h b hb
  obtain ⟨t,ht,x,u⟩ := smallerBall p c top (typed p.neg e).1 pos
  refine ⟨_,ht,x,fun i hi j h => r _ (typed p.neg h).2 ?_⟩
  rw [gap,p.inverse _ _ e,p.inverse _ _ h,neg_sub_neg]
  exact (gapSwap p i a).trans_lt (u i hi).2

end IU1795.Ordinary.Fourth
end
