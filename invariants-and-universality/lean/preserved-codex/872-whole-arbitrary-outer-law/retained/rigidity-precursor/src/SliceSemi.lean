import SliceFinite
namespace IU872.ZF.To823
open IU823FO Classical
noncomputable section
universe u
variable {M : Model.{u}} {o f g : Fn M}
set_option maxHeartbeats 3600000
set_option maxRecDepth 5000

open Computes
def Semi (o : Fn M) (P : N M → Prop) :=
  ∃ t, Computes o t ∧ ∀ i, P i ↔ ∃ w, t (cp i w) = 0
variable {P Q : N M → Prop}

theorem Semi.change (a : Semi o P) (e : ∀ i, P i ↔ Q i) : Semi o Q := by
  obtain ⟨f,h,v⟩ := a
  exact ⟨f,h,fun i => (e i).symm.trans (v i)⟩

theorem Semi.zero (a : Computes o f) : Semi o (fun i => f i = 0) :=
  ⟨_,a.ap ident.left,fun i => ⟨fun h => ⟨0,by rw [lo_cp]; exact h⟩,
    by rintro ⟨w,e⟩; rwa [lo_cp] at e⟩⟩

theorem Semi.lt (a : Computes o f) (b : Computes o g) : Semi o (fun i => f i < g i) :=
  (Semi.zero (a.iflt b (kon 0) (kon 1))).change (by 
    intro i
    split
    next a => exact ⟨fun _ => a,fun _ => rfl⟩
    next a => exact ⟨fun h => (nz h).elim,fun h => (a h).elim⟩)

theorem Semi.eq (a : Computes o f) (b : Computes o g) : Semi o (fun i => f i = g i) := by
  apply (Semi.zero (a.iflt b (kon 1) (b.iflt a (kon 1) (kon 0)))).change
  intro i
  split
  next e => exact ⟨fun h => (nz h).elim,fun h => (ne_of_lt e h).elim⟩
  split
  next e => exact ⟨fun h => (nz h).elim,fun h => (ne_of_lt e h.symm).elim⟩
  next a b => exact ⟨fun _ => anti ((total _ _).resolve_right b) ((total _ _).resolve_right a),fun _ => rfl⟩

theorem Semi.pull (s : Semi o P) (a : Computes o f) : Semi o (fun i => P (f i)) := by
  obtain ⟨t,h,e⟩ := s
  exact ⟨_,h.ap ((a.ap ident.left).pair ident.right),fun i => by simp only [lo_cp,hi_cp,e]⟩

theorem Semi.and (s : Semi o P) (r : Semi o Q) : Semi o (fun i => P i ∧ Q i) := by
  obtain ⟨t,h,e⟩ := s
  obtain ⟨u,k,d⟩ := r
  refine ⟨_,(h.ap (ident.left.pair ident.right.left)).ifz
    (k.ap (ident.left.pair ident.right.right)) (kon 1),?_⟩
  intro i
  simp only [lo_cp,hi_cp,e,d]
  constructor
  · rintro ⟨⟨v,hv⟩,⟨w,hw⟩⟩
    exact ⟨cp v w,by rw [lo_cp,hi_cp,ite_eq_left hv,hw]⟩
  · rintro ⟨w,hw⟩
    split at hw
    next a => exact ⟨⟨_,a⟩,⟨_,hw⟩⟩
    next => exact (nz hw).elim

theorem Semi.ex {R : N M → N M → Prop} (s : Semi o (fun i => R (lo i) (hi i))) :
    Semi o (fun i => ∃ x, R i x) := by
  obtain ⟨t,h,e⟩ := s
  refine ⟨_,h.ap ((ident.left.pair ident.right.left).pair ident.right.right),?_⟩
  intro i
  simp only [lo_cp,hi_cp]
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨w,p⟩ := (e (cp i x)).mp (by simp only [lo_cp,hi_cp]; exact hx)
    exact ⟨cp x w,by simp only [lo_cp,hi_cp]; exact p⟩
  · rintro ⟨w,hw⟩
    have p := (e (cp i (lo w))).mpr ⟨hi w,hw⟩
    simp only [lo_cp,hi_cp] at p
    exact ⟨_,p⟩

theorem Semi.all {R : N M → N M → Prop} (d : Computes o f)
    (s : Semi o (fun i => R (lo i) (hi i))) :
    Semi o (fun i => ∀ j, j < f i → R i j) := by
  obtain ⟨t,h,e⟩ := s
  let g := fun x j => t (cp (cp (lo x) j) (look (hi x) j))
  have u : Computes o (fun x => checkAll (g x) (f (lo x))) :=
    loop (s:=fun x j k => if k = 0 then g x j else 1) (d.ap ident.left) (kon _)
      (ident.right.right.ifz (h.ap ((ident.left.left.pair ident.right.left).pair
        (ident.left.right.look ident.right.left))) (kon _))
  have inside (x) : Inside (g x) :=
    (h.ap (((kon _).pair ident).pair ((kon _).look ident))).1
  refine ⟨_,u,fun i => ?_⟩
  have q (j) : R i j ↔ ∃ w, t (cp (cp i j) w) = 0 := by
    have p := e (cp i j)
    simp only [lo_cp,hi_cp] at p
    exact p
  constructor
  · intro a
    obtain ⟨w,c⟩ := finite_cert h.1 i (f i) (fun j hj => (q _).mp (a _ hj))
    refine ⟨w,(checkAll_zero (inside _) _).mpr ?_⟩
    simp only [g,lo_cp,hi_cp]
    exact c
  · rintro ⟨w,c⟩ j hj
    have y := (checkAll_zero (inside _) _).mp c j (by rw [lo_cp]; exact hj)
    simp only [g,lo_cp,hi_cp] at y
    exact (q _).mpr ⟨_,y⟩
end
end IU872.ZF.To823
