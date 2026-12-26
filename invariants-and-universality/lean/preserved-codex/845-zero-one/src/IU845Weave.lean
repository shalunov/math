import IU845Rows
import ICPair
namespace IU842
universe u
variable {V : Type u} [S : L.Structure V] {z w a b c d x y : V}
variable {i j k l m n f g p q u v t r s A B C D' H F R J K X T U Y : V}
noncomputable section
set_option maxRecDepth 7500
set_option maxHeartbeats 5000000


def strand845 (g i x p : V) := ∃ k, e k x ∧ ev845 g i k p
def weave845 (g i j x y t : V) :=
  ∀ p, e p t ↔ strand845 g i x p ∨ strand845 g j y p
def joined845 (C g i j R : V) := tape845 C R ∧
  ∀ x y t, e x C → e y C → (ev845 R x y t ↔ weave845 g i j x y t)

namespace ZF
variable (h : ZF z w)
include h

theorem weaveAt845 (cantor : ∀ x, e x C ↔ sub x w)
    (ig : inj g (box w w) (N w)) (i j : V) : ∃ R, joined845 C g i j R := by
  have : Nonempty V := ⟨z⟩
  have on (x y : V) : ∃! t, weave845 g i j x y t := by
    obtain ⟨t,pt⟩ := h.sep w (fun p => strand845 g i x p ∨ strand845 g j y p) (by fm)
    have ty {i x p : V} (s : strand845 g i x p) : e p w := by
      obtain ⟨_,_,_,_,gp⟩ := s
      exact (ig.1.typed gp).2
    have wt : weave845 g i j x y t :=
      fun p => (pt p).trans (and_iff_right_of_imp fun v => v.elim ty ty)
    exact ⟨t,wt,fun _ u => h.ext fun p => (u _).trans (wt p).symm⟩
  obtain ⟨R,fr,pr⟩ := h.assignOn (h.namedBox C C)
    (fun a t => ∃ x y, op x y a ∧ weave845 g i j x y t) (by fm) (members C)
    (by
      rintro a ⟨x,y,_,_,o⟩
      obtain ⟨t,wt,ut⟩ := on x y
      refine ⟨t,⟨x,y,o,wt⟩,?_⟩
      rintro s ⟨a,b,o',ws⟩
      rw [(opUnique o' o).1,(opUnique o' o).2] at ws
      exact ut s ws)
    (by
      rintro _ t _ ⟨x,y,_,wt⟩
      apply (cantor t).mpr
      intro p pt
      rcases (wt p).mp pt with ⟨_,_,_,_,gp⟩|⟨_,_,_,_,gp⟩ <;> exact (ig.1.typed gp).2)
  refine ⟨R,fr,?_⟩
  intro x y t xc yc
  constructor
  · rintro ⟨a,o,at'⟩
    obtain ⟨u,v,o',wt⟩ := ((pr a t).mp at').2
    rw [(opUnique o' o).1,(opUnique o' o).2] at wt
    exact wt
  intro wt
  obtain ⟨a,o⟩ := h.opExists x y
  exact ⟨a,o,(pr _ _).mpr ⟨⟨x,y,xc,yc,o⟩,x,y,o,wt⟩⟩

omit h in
theorem strandNe845 (ig : inj g (box w w) (N w)) (ij : i ≠ j)
    (a : strand845 g i x p) (b : strand845 g j y p) : False := by
  obtain ⟨_,_,u,ou,up⟩ := a
  obtain ⟨_,_,v,ov,vp⟩ := b
  rw [ig.2 _ _ _ up vp] at ou
  exact ij (opUnique ou ov).1

theorem weaveInj845 (cantor : ∀ x, e x C ↔ sub x w) (ig : inj g (box w w) (N w))
    (ni : N w i) (ij : i ≠ j) (xc : e x C) (ac : e a C)
    (tx : weave845 g i j x y t) (ta : weave845 g i j a b t) : x = a := by
  apply h.ext
  intro k
  by_cases nk : N w k
  · obtain ⟨p,ip,_⟩ := h.evAt845 (C := w) ig.1 ni nk
    have test {x y : V} (wx : weave845 g i j x y t) : e k x ↔ e p t := by
      refine ⟨fun kx => (wx _).mpr (.inl ⟨k,kx,ip⟩),?_⟩
      intro pt
      rcases (wx _).mp pt with ⟨l,lx,u,o,up⟩|s
      · obtain ⟨v,ov,vp⟩ := ip
        rw [ig.2 _ _ _ up vp] at o
        exact (opUnique o ov).2 ▸ lx
      exact (strandNe845 (x := w) ig ij ⟨k,nk,ip⟩ s).elim
    exact (test tx).trans (test ta).symm
  exact ⟨fun kx => (nk ((cantor x).mp xc k kx)).elim,fun ka => (nk ((cantor a).mp ac k ka)).elim⟩

omit h in
theorem weaveRev845 (tx : weave845 g i j x y t) : weave845 g j i y x t :=
  fun p => (tx p).trans or_comm

theorem rect845 (ig : inj g (box w w) (N w)) (ij : i ≠ j)
    (jr : joined845 C g i j R) (cy : cyl C k d A) :
    ∃ a b, sub a C ∧ sub b C ∧ ∀ x y t, e x C → e y C → ev845 R x y t →
      (e t A ↔ e x a ∧ e y b) := by
  have : Nonempty V := ⟨z⟩
  obtain ⟨a,pa⟩ := h.sep C (fun x => ∃ y t, e y C ∧ ev845 R x y t ∧ e t A) (by fm)
  obtain ⟨b,pb⟩ := h.sep C (fun y => ∃ x t, e x C ∧ ev845 R x y t ∧ e t A) (by fm)
  refine ⟨a,b,fun x xa => ((pa _).mp xa).1,fun y yb => ((pb _).mp yb).1,?_⟩
  intro x y t xc yc et
  refine ⟨fun ta => ⟨(pa _).mpr ⟨xc,y,t,yc,et,ta⟩,(pb _).mpr ⟨yc,x,t,xc,et,ta⟩⟩,?_⟩
  rintro ⟨xa,yb⟩
  obtain ⟨v,s,vc,es,sa⟩ := ((pa _).mp xa).2
  obtain ⟨u,r,uc,er,ra⟩ := ((pb _).mp yb).2
  have ts := (jr.2 _ _ _ xc vc).mp es
  have tr := (jr.2 _ _ _ uc yc).mp er
  have tt := (jr.2 _ _ _ xc yc).mp et
  obtain ⟨q,_,qt⟩ := et
  refine (cy t).mpr ⟨(jr.1.typed qt).2,?_⟩
  intro p pk
  have ds := ((cy _).mp sa).2 p pk
  have dr := ((cy _).mp ra).2 p pk
  rw [ts] at ds
  rw [tr] at dr
  rw [tt]
  constructor
  · intro pd
    rcases ds.mp pd with a|b
    · exact .inl a
    rcases dr.mp pd with a|b'
    · exact (strandNe845 ig ij a b).elim
    exact .inr b'
  exact fun v => v.elim (fun l => ds.mpr (.inl l)) fun r => dr.mpr (.inr r)

end ZF
end
end IU842
