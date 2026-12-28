import TreeEquality
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K T S a b c f g i j k χ x y z : V.obj}
variable {E F R L P N D₀ Q p q r d s t u v w n m l : V.obj}

variable {W : Stock V} {J B₀ : V.obj}
variable {α β γ δ ε ζ η θ ι κ μ ν ξ ο ρ σ τ φ ψ : V.obj}

open Fragment FirstTrace IU11121.Forcing IU11121.Extension
variable {forms : List Formula}

def CheckDown (V : ZFCModel.{0}) (P u y t w : V.obj) :=
  Checked V P y w ∧ V.atPair u w t

def GroundChild (V : ZFCModel.{0}) (P x w y : V.obj) :=
  V.mem y x ∧ Checked V P y w

def CheckOps (V : ZFCModel.{0}) (H A : V.obj) :=
  Finds3 V H (CheckDown V (pres V).carrier) A ∧ Finds V H (GroundChild V (pres V).carrier) A

theorem check_ops (V : ZFCModel.{0}) (H : V.obj) : Enough V H (CheckOps V H) := by
  unfold CheckOps
  apply Enough.both
  · apply find3
    intro a b c i j
    exact (dChecked V a c j).both (D.atPair V b j i)
  apply find2
  intro a b c i
  exact (D.atom V i b).both (dChecked V a i c)

def CheckError (V : ZFCModel.{0}) (P A f v x : V.obj) :=
  ∃ u i j w, V.mem u A ∧ Checked V P x u ∧ V.atPair f x i ∧ V.atPair f u j ∧ V.atPair v j w ∧ i ≠ w

theorem dCheckError (V : ZFCModel.{0}) (P A f v x : Nat) :
    V.D (fun s => CheckError V (s P) (s A) (s f) (s v) (s x)) := by
  unfold CheckError
  repeat first | apply dChecked | apply D.some | apply D.both | apply D.atPair
               | apply D.atom | apply D.neg | apply D.equal



namespace Atomic
variable (h : Atomic W H A U f p F g forms)
include h

theorem check_step (e : Read.Evaluation V U F R v) (r : CheckOps V H A)
    (m : V.mem x A) (n : V.mem u A) (b : Checked V (pres V).carrier x u)
    (ih : ∀ y w, V.mem y x → V.mem y A → V.mem w A → Checked V (pres V).carrier y w →
      V.app f y = V.app v (V.app f w)) :
    V.app f x = V.app v (V.app f u) := by
  have d := h.hull.ready.candidate.slice
  have s := d.d.hull.inside
  obtain ⟨T,g,k⟩ := b
  apply V.laws.ext
  intro z
  rw [d.d.graph.image m,h.rule e n]
  constructor
  · rintro ⟨y,l,o,rfl⟩
    obtain ⟨t,p⟩ := h.hull.master.filter.nonempty
    obtain ⟨j,a⟩ := h.old p
    obtain ⟨w,q,w'⟩ := (g x u k).1 _ o
    have w₀ := w' _ (((pres V).valid _).mpr a)
    have m₀ := Read.stays d.trans (s _ n) (F := F) (y := w) ⟨_,p,w₀⟩
    obtain ⟨_,l₀,b₀,g₀⟩ := r.1 d.d.hull.pairs _ _ _ n l j ⟨_,m₀,⟨T,g,q⟩,w₀⟩
    exact ⟨_,l₀,⟨_,p,g₀⟩,(ih _ _ o l l₀ b₀).symm⟩
  rintro ⟨w,l,⟨t,_,b⟩,rfl⟩
  obtain ⟨_,l₀,j⟩ := (g x u k).2 _ _ b
  obtain ⟨_,q,o,p⟩ := r.2 _ _ m l ⟨_,d.trans _ (s _ m) _ l₀,l₀,T,g,j⟩
  exact ⟨_,q,o,ih _ _ o q l p⟩

theorem checked (e : Read.Evaluation V U F R v) (r : CheckOps V H A)
    (m : V.mem x A) (n : V.mem u A) (b : Checked V (pres V).carrier x u) :
    V.app f x = V.app v (V.app f u) := by
  have d := h.hull.ready.candidate.slice.d.maps.1
  obtain ⟨B,z⟩ := V.cut A (push (pres V).carrier (push A (push f (V.env v))))
    (fun s => CheckError V (s 1) (s 2) (s 3) (s 4) (s 0)) (dCheckError V 1 2 3 4 0)
  change ∀ x, V.mem x B ↔ V.mem x A ∧ CheckError V (pres V).carrier A f v x at z
  have bad {x y} (a : V.mem x A) (w : V.mem y A) (c : Checked V (pres V).carrier x y)
      (g : V.app f x ≠ V.app v (V.app f y)) : V.mem x B :=
    (z _).mpr ⟨a,_,_,_,_,w,c,(d.2 _ a).2,(d.2 _ w).2,(e.map.2 _ (d.2 _ w).1).2,g⟩
  by_contra g
  obtain ⟨i,l,min⟩ := V.laws.foundation _ (nonempty_set (bad m n b g))
  obtain ⟨a,y,_,_,_,w,c,p,q,j,k⟩ := (z _).mp l
  apply k
  rw [← map_at d p,← map_at e.map j,← map_at d q]
  apply h.check_step e r a w c
  intro u t r i j g
  exact Classical.byContradiction fun b => min _ r (bad i j g b)
end Atomic

end IU13B2.Dyadic.InternalTree
