import TreeMeets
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

def Every (V : ZFCModel.{0}) (E j N a : V.obj) :=
  ∀ i x, V.atPair j i x → Test V E a x N

theorem dEvery (V : ZFCModel.{0}) (E j N a : Nat) :
    V.D (fun s => Every V (s E) (s j) (s N) (s a)) := by
  unfold Every
  repeat first | apply dTest | apply D.every | apply D.atPair | apply D.imp

theorem test_below (v : Refines (first V) q p) (z : Test V (pres V).edges p x y) :
    Test V (pres V).edges q x y := by
  rcases z with k|k
  · exact .inl ((seek_iff v.1).mpr (((seek_iff v.2.1).mp k).mono v))
  exact .inr fun _ e => k _ (((pres V).edge _ _).mpr ((((pres V).edge _ _).mp e).trans v))

theorem decide_all (N : V.obj) (m : V.Map j V.omega X) (v : Valid V p) :
    ∃ q, Refines (first V) q p ∧ Every V (pres V).edges j N q := by
  let P := (pres V).carrier
  let E := (pres V).edges
  obtain ⟨_,r⟩ := V.relate V.omega (V.power P) (push j (push P (push E (V.env N))))
    (fun e => ∃ x, V.atPair (e 2) (e 0) x ∧ DenseTest V (Test V) (e 3) (e 4) x (e 5) (e 1)) (by
      unfold DenseTest
      repeat first | apply dTest | apply D.some | apply D.both | apply D.atPair | apply D.every
                   | apply D.iff | apply D.atom)
  change V.Rel V.omega (V.power P) _ (fun i B =>
    ∃ x, V.atPair j i x ∧ DenseTest V (Test V) P E x N B) at r
  obtain ⟨f,g,l⟩ := select r (by
    intro i b
    obtain ⟨_,d⟩ := V.cut P (push E (push (V.app j i) (V.env N)))
      (fun e => Test V (e 1) (e 0) (e 2) (e 3)) (dTest V 1 0 2 3)
    exact ⟨_,(V.laws.power_spec _ _).mpr (fun _ u => ((d _).mp u).1),_,(m.2 _ b).2,d⟩)
  obtain ⟨B,t⟩ := image_graph g
  obtain ⟨_,c,k⟩ := t (V.refl_bound _)
  have z := V.laws.infinity.1.1
  obtain ⟨_,w⟩ := walk_small (refl P) (((pres V).valid _).mpr v)
    c ⟨_,(k _).mpr ⟨_,z,rfl⟩⟩
  obtain ⟨q,y⟩ := master_exists w.desc
  refine ⟨_,w.start ▸ y.lower _ z,?_⟩
  intro i x b
  have a := (pair_domain m b).1
  obtain ⟨u,t,d⟩ := l _ a
  have eq := (map_at m t).symm.trans (map_at m b)
  subst u
  have den : DenseIn V P (V.app f i) := by
    refine ⟨fun _ n => ((d _).mp n).1,?_⟩
    intro r h
    obtain ⟨_,o,s⟩ := test_decide x N (((pres V).valid _).mp h)
    exact ⟨_,(d _).mpr ⟨((pres V).valid _).mpr o.1,s⟩,o.2.2⟩
  obtain ⟨_,e,l⟩ := w.meets _ ((k _).mpr ⟨_,a,rfl⟩) den
  exact test_below (y.lower _ e) (((d _).mp l).2)

end IU13B2.Dyadic.InternalTree
