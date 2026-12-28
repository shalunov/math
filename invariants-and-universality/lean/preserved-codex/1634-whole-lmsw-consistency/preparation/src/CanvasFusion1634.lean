import CanvasOrder1634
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

theorem persist (h : g.law g.H z i x y q) (l : Strong V p q)
    (hx : V.mem x (vertices V q)) (hy : V.mem y (vertices V q)) : g.law g.H z i x y p := by
  obtain ⟨t,u,m,s⟩ := h
  refine ⟨t,u,l.trans m,?_⟩
  rwa [l.2.2.2 _ _ hx hy]

theorem closed (g : System V) (r : V.obj) : Closed (g.cut r) := by
  intro p hp A sz h d
  have a (x) (m : V.mem x A) := (h x m).1.1
  have joint (x y) (hx : V.mem x A) (hy : V.mem y A) :
      ∃ z, V.mem z A ∧ Strong V z x ∧ Strong V z y := by
    rcases d _ _ hx hy with l|l
    · exact ⟨x,hx,Canvas.refl _ _,l.2.2⟩
    exact ⟨y,hy,l.2.2,Canvas.refl _ _⟩
  by_cases hm : ∃ x, V.mem x A
  swap
  · exact ⟨_,self hp,fun _ m => (hm ⟨_,m⟩).elim⟩
  obtain ⟨x,hx⟩ := hm
  have s (x) (m : V.mem x A) := (a _ m).2.1.2
  have v (x) (m : V.mem x A) := (a _ m).2.2.1.2
  obtain ⟨S,ss,su⟩ := fold (stDF V) (omegaInf V) sz s
  obtain ⟨D,ds,du⟩ := fold (vtDF V) (omegaInf V) sz v
  obtain ⟨P,_,pu⟩ := fold (inkDF V) (omegaInf V) sz
    (fun _ m => edges_bound (a _ m).2.2.2.1 (s _ m) (v _ m))
  obtain ⟨E,_,eu⟩ := fold (bitsDF V) (omegaInf V) sz
    (fun _ m => edges_bound (a _ m).2.2.2.2.2 (v _ m) (v _ m))
  let w := tile V S D P E
  have se : stages V w = S := by simp only [w,tile,stages,π₀_pair]
  have de : vertices V w = D := by simp only [w,tile,vertices,π₀_pair,π₁_pair]
  have pe : ink V w = P := by simp only [w,tile,ink,π₀_pair,π₁_pair]
  have ee : bits V w = E := by simp only [w,tile,bits,π₁_pair]
  rw [←se] at ss su
  rw [←de] at ds du
  rw [←pe] at pu
  rw [←ee] at eu
  have b (t) (m : V.mem t A) : Strong V w t := by
    refine ⟨fun _ i => (su _).mpr ⟨_,m,i⟩,fun _ i => (du _).mpr ⟨_,m,i⟩,?_,?_⟩
    · intro i y hi hy
      refine ⟨?_,fun k => (pu _).mpr ⟨_,m,k⟩⟩
      intro k
      obtain ⟨_,l,j⟩ := (pu _).mp k
      obtain ⟨_,_,f,g⟩ := joint _ _ m l
      exact (f.2.2.1 _ _ hi hy).mp (g.marked (a _ l) j)
    intro i y hi hy
    refine ⟨?_,fun k => (eu _).mpr ⟨_,m,k⟩⟩
    intro k
    obtain ⟨_,l,j⟩ := (eu _).mp k
    obtain ⟨_,_,f,g⟩ := joint _ _ m l
    have q := (a _ l).ed j
    exact (f.2.2.2 _ _ hi hy).mp ((g.2.2.2 _ _ q.1 q.2).mpr j)
  have raw : Raw V g.T g.R w := by
    refine ⟨by rw [se,de,pe,ee],⟨?_,ss⟩,⟨?_,ds⟩,?_,?_,?_⟩
    · intro z hz
      obtain ⟨_,l,k⟩ := (su _).mp hz
      exact (a _ l).2.1.1 _ k
    · intro z hz
      obtain ⟨_,l,k⟩ := (du _).mp hz
      exact (a _ l).2.2.1.1 _ k
    · intro z hz
      obtain ⟨_,l,k⟩ := (pu _).mp hz
      obtain ⟨_,_,f,g,e⟩ := (a _ l).2.2.2.1 _ k
      exact ⟨_,_,(b _ l).1 _ f,(b _ l).2.1 _ g,e⟩
    · intro z hz
      obtain ⟨_,l,k⟩ := (pu _).mp hz
      exact (a _ l).2.2.2.2.1 _ k
    intro z hz
    obtain ⟨_,l,k⟩ := (eu _).mp hz
    obtain ⟨_,_,f,g,e⟩ := (a _ l).2.2.2.2.2 _ k
    exact ⟨_,_,(b _ l).2.1 _ f,(b _ l).2.1 _ g,e⟩
  have ok : (g.cut r).valid w := by
    refine ⟨raw,?_,?_⟩
    · intro z hz
      obtain ⟨_,l,k⟩ := (du _).mp hz
      exact (h _ l).1.2.1 _ k
    intro z hz i y u l k
    obtain ⟨_,t,o⟩ := (pu _).mp l
    obtain ⟨_,m,n⟩ := (pu _).mp k
    obtain ⟨_,c,f,e⟩ := joint _ _ t m
    have iz := f.marked (a _ t) o
    have iy := e.marked (a _ m) n
    obtain ⟨v,w⟩ := (h _ c).1.2.2 _ hz _ _ u iz iy
    have i := ((a _ c).pt iz).2
    have j := ((a _ c).pt iy).2
    exact ⟨persist v (b _ c) i j,persist w (b _ c) j i⟩
  have low t m : Refines (g.cut r) w t := ⟨ok,(h _ m).1,b t m⟩
  exact ⟨w,(low x hx).trans (h _ hx),low⟩
end System
end Canvas
end
end IU1634.Native
