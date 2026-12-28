import TreeReadRule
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

def Coincide (V : ZFCModel.{0}) (f v x y : V.obj) :=
  ∃ a b z, V.atPair f x a ∧ V.atPair f y b ∧ V.atPair v a z ∧ V.atPair v b z

def Incorrect (V : ZFCModel.{0}) (A E F f v x : V.obj) :=
  ∃ y, V.mem y A ∧ ¬ (EqualAt V E F x y ↔ Coincide V f v x y)

theorem dIncorrect (V : ZFCModel.{0}) (A E F f v x : Nat) :
    V.D (fun s => Incorrect V (s A) (s E) (s F) (s f) (s v) (s x)) := by
  unfold Incorrect EqualAt Coincide
  repeat first | apply dBisim | apply D.iff | apply D.neg | apply D.some | apply D.both
               | apply D.atom | apply D.atPair

theorem coincident (i : V.Map f A U) (j : V.Map v U R) (x₀ : V.mem x A) (y₀ : V.mem y A) :
    Coincide V f v x y ↔ V.app v (V.app f x) = V.app v (V.app f y) := by
  constructor
  · rintro ⟨_,_,_,p,q,r,s⟩
    rw [map_at i p,map_at i q,map_at j r,map_at j s]
  intro e
  have a := (j.2 _ (i.2 _ x₀).1).2
  rw [e] at a
  exact ⟨_,_,_,(i.2 _ x₀).2,(i.2 _ y₀).2,a,(j.2 _ (i.2 _ y₀).1).2⟩



namespace Atomic
variable (h : Atomic W H A U f p F g forms)
include h

theorem equality (e : Read.Evaluation V U F R v) (m : V.mem x A) (n : V.mem y A) :
    EqualAt V (pres V).edges F x y ↔ V.app v (V.app f x) = V.app v (V.app f y) := by
  have s := h.hull.ready.candidate.slice
  have j := s.d.maps.1
  obtain ⟨B,b⟩ := V.cut A (push A (push (pres V).edges (push F (push f (V.env v)))))
    (fun u => Incorrect V (u 1) (u 2) (u 3) (u 4) (u 5) (u 0)) (dIncorrect V 1 2 3 4 5 0)
  change ∀ i, V.mem i B ↔ V.mem i A ∧ Incorrect V A (pres V).edges F f v i at b
  have bad {x y} (l : V.mem x A) (k : V.mem y A)
      (d : ¬ (EqualAt V (pres V).edges F x y ↔ V.app v (V.app f x) = V.app v (V.app f y))) :
      V.mem x B := (b _).mpr ⟨l,_,k,fun u => d (u.trans (coincident j e.map l k))⟩
  by_contra d
  obtain ⟨i,u,min⟩ := BinaryNames.raw_name_minimal s.trans
    (B := B) (fun _ l => s.d.hull.inside _ (((b _).mp l).1)) ⟨_,bad m n d⟩
  obtain ⟨i₀,y,y₀,k⟩ := (b i).mp u
  apply k
  rw [coincident j e.map i₀ y₀]
  apply h.step e i₀ _ y₀
  intro a u t z l
  exact Classical.byContradiction fun w => min _ (bad u l w) (Read.falls t)

theorem membership (e : Read.Evaluation V U F R v) (m : V.mem x A) (n : V.mem y A) :
    Found V (pres V).edges F x y ↔ V.mem (V.app v (V.app f x)) (V.app v (V.app f y)) := by
  rw [h.find m n,h.rule e n]
  exact exists_congr fun _ => and_congr_right fun i => and_congr_right fun _ =>
    (h.equality e m i).trans eq_comm
end Atomic

end IU13B2.Dyadic.InternalTree
