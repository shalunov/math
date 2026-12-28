import CanvasWalk1634
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
namespace IU1634.Native
open IU16410 (ZFCModel ordered_inj)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing
open IU16410.Construct (join join_iff join_bound)
noncomputable section
namespace Canvas
open Lock
variable {V : ZFCModel.{0}} {T B k K A d r i p q t : V.obj}

variable {X Y Z H C R S L F O W u j m x y z : V.obj}
namespace System
variable {g : System V}

theorem limit (g : System V) (sz : V.AtMost A V.omega) (hp : V.mem p A)
    (d : Descending (g.cut r) A) (down : ∀ t, V.mem t A → Refines (g.cut r) t p) :
    ∃ q, (g.cut r).valid q ∧ (∀ t, V.mem t A → Strong V q t) ∧
      ∀ y, V.mem y (vertices V q) → ∃ t, V.mem t A ∧ V.mem y (vertices V t) := by
  obtain ⟨q,k,m⟩ := g.closed r p (down _ hp).1 A sz down d
  have a := k.1.1
  have v (t) (ht : V.mem t A) := (down t ht).1.1
  have joint (x y) (hx : V.mem x A) (hy : V.mem y A) :
      ∃ z, V.mem z A ∧ Strong V z x ∧ Strong V z y := by
    rcases d _ _ hx hy with l|l
    · exact ⟨x,hx,Canvas.refl _ _,l.2.2⟩
    exact ⟨y,hy,l.2.2,Canvas.refl _ _⟩
  obtain ⟨S,ss,su⟩ := fold (stDF V) (omegaInf V) sz (fun _ h => (v _ h).2.1.2)
  obtain ⟨D,ds,du⟩ := fold (vtDF V) (omegaInf V) sz (fun _ h => (v _ h).2.2.1.2)
  obtain ⟨P,i⟩ := V.defineSet (ink V q) (fun t => V.mem (π₀ V t) S ∧ V.mem (π₁ V t) D)
    ((DP.mem (fieldDF V false (DF.input _)) (DF.const _ _)).both
      (DP.mem (fieldDF V true (DF.input _)) (DF.const _ _)))
  obtain ⟨E,e⟩ := V.defineSet (bits V q) (fun t => V.mem (π₀ V t) D ∧ V.mem (π₁ V t) D)
    ((DP.mem (fieldDF V false (DF.input _)) (DF.const _ _)).both
      (DP.mem (fieldDF V true (DF.input _)) (DF.const _ _)))
  let w := tile V S D P E
  have se : stages V w = S := by simp only [w,tile,stages,π₀_pair]
  have de : vertices V w = D := by simp only [w,tile,vertices,π₀_pair,π₁_pair]
  have pe : ink V w = P := by simp only [w,tile,ink,π₀_pair,π₁_pair]
  have ee : bits V w = E := by simp only [w,tile,bits,π₁_pair]
  rw [←se] at ss su i
  rw [←de] at ds du i e
  rw [←pe] at i
  rw [←ee] at e
  have b t (h : V.mem t A) : Strong V w t := by
    have l := (m _ h).2.2
    have si : V.sub (stages V t) (stages V w) := fun _ j => (su _).mpr ⟨_,h,j⟩
    have di : V.sub (vertices V t) (vertices V w) := fun _ j => (du _).mpr ⟨_,h,j⟩
    refine ⟨si,di,?_,?_⟩
    · intro x y hx hy
      refine (Iff.trans ?_ (l.2.2.1 _ _ hx hy))
      unfold IU16410.Sets.atPair
      rw [i,π₀_pair,π₁_pair,and_iff_left (And.intro (si _ hx) (di _ hy))]
    intro x y hx hy
    refine (Iff.trans ?_ (l.2.2.2 _ _ hx hy))
    unfold IU16410.Sets.atPair
    rw [e,π₀_pair,π₁_pair,and_iff_left (And.intro (di _ hx) (di _ hy))]
  have sub : V.sub (vertices V w) (vertices V q) := by
    intro x hx
    obtain ⟨_,u,x⟩ := (du _).mp hx
    exact (m _ u).2.2.2.1 _ x
  have raw : Raw V g.T g.R w := by
    refine ⟨by rw [se,de,pe,ee],⟨?_,ss⟩,⟨fun _ y => a.2.2.1.1 _ (sub _ y),ds⟩,?_,
      fun _ h => a.2.2.2.2.1 _ ((i _).mp h).1,?_⟩
    · intro z hz
      obtain ⟨_,l,t⟩ := (su _).mp hz
      exact (v _ l).2.1.1 _ t
    · intro z hz
      obtain ⟨h,f,l⟩ := (i _).mp hz
      obtain ⟨_,_,_,_,rfl⟩ := a.2.2.2.1 _ h
      rw [π₀_pair] at f
      rw [π₁_pair] at l
      exact ⟨_,_,f,l,rfl⟩
    intro z hz
    obtain ⟨h,f,l⟩ := (e _).mp hz
    obtain ⟨_,_,_,_,rfl⟩ := a.2.2.2.2.2 _ h
    rw [π₀_pair] at f
    rw [π₁_pair] at l
    exact ⟨_,_,f,l,rfl⟩
  refine ⟨w,⟨raw,fun _ h => k.1.2.1 _ (sub _ h),?_⟩,b,fun _ h => (du _).mp h⟩
  intro z hz j y hy iz iy
  obtain ⟨_,a1,sj⟩ := (su _).mp (raw.pt iz).1
  obtain ⟨_,a2,vz⟩ := (du _).mp (raw.pt iz).2
  obtain ⟨_,a3,vy⟩ := (du _).mp (raw.pt iy).2
  obtain ⟨_,a4,x1,x2⟩ := joint _ _ a1 a2
  obtain ⟨_,a5,x4,x3⟩ := joint _ _ a4 a3
  have f := (x4.trans x1).1 _ sj
  have c := (x4.trans x2).2.1 _ vz
  have n := x3.2.1 _ vy
  have l := b _ a5
  have o := (down _ a5).1.2.2 z hz j y hy ((l.2.2.1 _ _ f c).mp iz) ((l.2.2.1 _ _ f n).mp iy)
  exact ⟨persist o.1 l c n,persist o.2 l n c⟩
end System
end Canvas
end
end IU1634.Native
