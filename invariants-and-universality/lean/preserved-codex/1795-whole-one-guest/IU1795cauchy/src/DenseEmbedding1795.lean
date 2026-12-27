import InternalCompleteness1795

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Ordinary.Cauchy
open IU1795.Ordinary.Fourth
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

variable {U P A₁ I δ Z e o Q X : S.{u}} {α : Type (u+2)} [NormedAddCommGroup α]
open Filter Topology

variable (p : Evaluation V N U P e A₁ I Z δ (normAddGroupNorm α))
variable (d₀ : Evaluation V N X P₀ E₀ A₀ I₀ Y D₀ (normAddGroupNorm α))
variable {o' : S.{u}}

theorem embedding (c : Frame V m) (tp : Top p o) (td : Top d₀ o') (hg : g ∈ V)
    (fn : SetFunction U X g) (read : ∀ a d, pairSet a d ∈ g → d₀.val d = p.val a) :
    Images.TopEmbedding V (tuple U e A₁ I o Z δ) (tuple X E₀ A₀ I₀ o' Y D₀) g := by
  have same {a b x y} (h : pairSet a x ∈ g) (k : pairSet b y ∈ g) :
      gap d₀ x y = gap p a b := by rw [gap,gap,read _ _ h,read _ _ k]
  refine ⟨⟨hg,⟨fn,?_⟩,?_⟩,?_,?_⟩
  · intro i _ a ha b hb l r
    exact (p.same _ ha _ hb).mpr ((read _ _ l).symm.trans (read _ _ r))
  · intro a b z x y w h i j k
    exact (sumIff d₀ (typed fn i).2 (typed fn j).2 (typed fn k).2).mpr
      (by rw [read _ _ i,read _ _ j,read _ _ k,p.addition _ _ _ h])
  · intro B hB
    obtain ⟨hv,_,nb⟩ := (td.2 _).mp hB
    obtain ⟨s,hs,t⟩ := separate c p.space (fun a => ∃ x ∈ B, pairSet a x ∈ g)
      ((con c hv).some ((con c hg).edge (var c).wk (var c)))
    refine ⟨_,(tp.2 _).mpr ⟨hs,fun _ h => ((t _).mp h).1,?_⟩,?_⟩
    · intro a ha
      obtain ⟨_,x,hx,u⟩ := (t _).mp ha
      obtain ⟨ε,pos,w⟩ := nb x hx
      refine ⟨ε,pos,fun b hb v => ?_⟩
      obtain ⟨y,hy,l⟩ := (fn.2 _ hb).1
      exact (t _).mpr ⟨hb,y,w _ hy (by rwa [same u l]),l⟩
    intro a ha y u
    refine ⟨fun h => ?_,fun v => (t _).mpr ⟨ha,_,v,u⟩⟩
    obtain ⟨_,x,hx,l⟩ := (t _).mp h
    exact (PSet.Mem.congr_left (unique fn u l)).mpr hx
  intro B' hB
  obtain ⟨hv,_,nb⟩ := (tp.2 _).mp hB
  let allowed := fun (w : S.{u}) => ∀ x ∈ U, ∀ y ∈ w, pairSet x y ∈ g → x ∈ B'
  have eligible {A : Type (u+2)} {R : Env B → A → Prop} {w : A → S.{u}} (t : T c R w) :
      D c R (fun r => allowed (w r)) :=
    (con c p.space).all (t.wk.all (((con c hg).edge (var c).wk (var c)).imp
      ((var c).wk.mem (con c hv))))
  obtain ⟨s,hs,t⟩ := separate c d₀.space (fun y => ∃ w ∈ o', y ∈ w ∧ allowed w)
    ((con c td.1).some (((var c).wk.mem (var c)).and (eligible (var c))))
  refine ⟨_,(td.2 _).mpr ⟨hs,fun _ h => ((t _).mp h).1,?_⟩,?_⟩
  · intro a ha
    obtain ⟨_,w,hw,h,u⟩ := (t _).mp ha
    obtain ⟨ε,pos,v⟩ := ((td.2 _).mp hw).2.2 _ h
    exact ⟨ε,pos,fun b hb l => (t _).mpr ⟨hb,_,hw,v _ hb l,u⟩⟩
  intro a ha x l
  constructor
  · intro h
    obtain ⟨ε,pos,v⟩ := nb _ h
    obtain ⟨w,hw,hx,u⟩ := smallerBall d₀ c td (typed fn l).2 pos
    exact (t _).mpr ⟨(typed fn l).2,_,hw,hx,fun b hb y hy k =>
      v _ hb (by rw [← same l k]; exact (u _ hy).2)⟩
  intro h
  obtain ⟨_,_,_,u,v⟩ := (t _).mp h
  exact v _ ha _ u l

end IU1795.Ordinary.Cauchy
end
