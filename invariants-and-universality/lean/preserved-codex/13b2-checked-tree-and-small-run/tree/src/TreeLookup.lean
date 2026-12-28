import TreePrepared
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

open Fragment FirstTrace IU11121.Forcing
variable {forms : List Formula}

def Edges (V : ZFCModel.{0}) (X Q a L : V.obj) :=
  V.Rel Q Q L (fun x y => Edge V V.omega X a (V.ordered x y))

def Maximal (V : ZFCModel.{0}) (Q L B : V.obj) :=
  V.sub B Q ∧ Bank13B2.anti V Q L B ∧
    ∀ x, V.mem x Q → ∃ y, V.mem y B ∧ Bank13B2.common V Q L x y

def ReadsTable (V : ZFCModel.{0}) (Q N F B : V.obj) :=
  ∀ q, V.mem q B ↔ V.mem q Q ∧ ∃ t, V.mem t F ∧ V.atPair N q t

theorem tables (V : ZFCModel.{0}) (Q N F : V.obj) : ∃ B, ReadsTable V Q N F B := by
  obtain ⟨_,u⟩ := V.cut Q (push F (V.env N))
    (fun e => ∃ t, V.mem t (e 1) ∧ V.atPair (e 2) (e 0) t) (by int16410)
  exact ⟨_,u⟩

theorem edges (V : ZFCModel.{0}) (X Q a : V.obj) : ∃ L, Edges V X Q a L := by
  obtain ⟨L,e⟩ := V.relate Q Q (push V.omega (push X (V.env a)))
    (fun s => ∃ z, z = V.ordered (s 0) (s 1) ∧ Edge V (s 2) (s 3) (s 4) z)
    (by apply D.some; apply D.both; apply D.orderedEq; apply dEdge)
  refine ⟨L,e.1,fun i j x y => (e.2 i j x y).trans ?_⟩
  exact ⟨by rintro ⟨_,rfl,w⟩; exact w,fun w => ⟨_,rfl,w⟩⟩

structure ChosenHull (W : Stock V) (H A U f p F g : V.obj) (forms : List Formula) : Prop where
  ready : Prepared W H A U f forms
  schedule : Walk V (V.app f (pres V).carrier) U p g
  master : FirstMaster V U (V.app f (C V)) (V.app f (pres V).carrier) p F g (V.sUnion F)
namespace ChosenHull
variable (h : ChosenHull W H A U f p F g forms)
include h

theorem lookup (n : V.mem N A) (r : ReadsTable V (V.app f W.Q) (V.app f N) F B)
    (u : V.mem q W.Q) (m : V.mem q A) :
    V.mem q B ↔ ∃ t, V.mem t F ∧ V.atPair N q t := by
  have c := h.ready.candidate
  have d := c.slice.d
  rw [r,and_iff_right ((d.stock W c.second).mpr ⟨u,m⟩)]
  refine exists_congr fun t => and_congr_right fun y => ?_
  obtain ⟨a,v⟩ := c.slice.entry.mp (h.master.filter.sub _ y)
  have w := d.graph_entry n m a
  rwa [d.second (W := W) u m,d.assignment v a] at w

theorem tape : V.Map (V.sUnion F) (V.app f (C V)) (V.app f (C V)) := by
  have c := h.ready.candidate.slice
  have v := h.master.master.valid
  have point {x y} (r : V.atPair (V.sUnion F) x y) :
      V.mem x (V.app f (C V)) ∧ V.mem y (V.app f (C V)) := by
    obtain ⟨_,e,k⟩ := (V.laws.union_spec _ _).mp r
    exact c.support (h.master.filter.sub _ e) k
  have row {x y} (r : V.atPair (V.sUnion F) x y) :=
    V.laws.application _ _ _ r fun t e => v.2.1 _ _ _ e r
  constructor
  · intro t u
    obtain ⟨x,y,_,_,rfl⟩ := v.1 _ u
    exact ⟨x,(point u).1,congrArg (V.ordered x) (row u).symm⟩
  intro x e
  obtain ⟨y,r⟩ := (h.master.domain x).mpr e
  rw [row r]
  exact ⟨(point r).2,r⟩
end ChosenHull

end IU13B2.Dyadic.InternalTree
