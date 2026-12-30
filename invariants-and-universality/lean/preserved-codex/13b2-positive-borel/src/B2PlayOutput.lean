import B2PlayContinuity
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}
open IU16410.ZFCModel.Bank13B2 StemCode Rise
variable {π A U D H L R Q K Z P F N W : V.obj}

variable {i j n d e y₀ y₁ D₀ D₁ J δ : V.obj} {r : Bool}

theorem play_output (V : ZFCModel.{0}) (r : Bool) (U B : V.obj) :
    ∃ y, V.mem y (C V) ∧ playRead V r U B y := by
  obtain ⟨y,v⟩ := V.cut V.omega (push U (V.env B))
    (fun s => ∃ i b, i = seenLength V r (s 0) ∧ V.atPair (s 1) i b ∧ V.mem b (s 2))
    (by cases r <;> simp only [seenLength, Bool.false_eq_true, ite_false, ite_true] <;> sets16410)
  exact ⟨y,(V.laws.power_spec _ _).mpr (fun _ m => ((v _).mp m).1),
    fun _ n => (v _).trans (and_iff_right n)⟩

theorem playMachine.outputs (p : playMachine V X a D₀ D₁) (r : Bool) (B : V.obj) :
    ∃ f, V.Map f (C V) (C V) ∧ ∀ x, V.mem x (C V) → ∃ U,
      gamePath V X a D₀ D₁ x U ∧ playRead V r U B (V.app f x) := by
  obtain ⟨F,v⟩ := V.map_space V.omega X
  obtain ⟨_,q⟩ := V.relate (C V) (C V)
    (push F (push V.empty (push a (push V.omega (push D₀ (push D₁ (V.env B)))))))
    (fun s => ∃ u, V.mem u (s 2) ∧ V.atPair u (s 3) (s 4) ∧
      (∀ n, V.mem n (s 5) → ∀ j b c, j = V.succ n → V.atPair u n b → V.atPair u j c →
        turnAt V (s 6) (s 7) (s 0) n b c) ∧
      ∀ n, V.mem n (s 5) → (V.mem n (s 1) ↔ ∃ i b, i = seenLength V r n ∧
        V.atPair u i b ∧ V.mem b (s 8)))
    (by cases r <;> simp only [seenLength, Bool.false_eq_true, ite_false, ite_true,turnAt] <;>
      sets16410)
  obtain ⟨f,m,z⟩ := select q (by
    intro x _
    obtain ⟨u,k⟩ := p.path x
    obtain ⟨y,b,h⟩ := play_output V r u B
    refine ⟨y,b,u,(v _).mpr k.1,k.2.1,?_,h⟩
    rintro n i _ g d rfl
    exact k.2.2 _ i g d)
  refine ⟨f,m,?_⟩
  intro x h
  obtain ⟨u,k,c,t,b⟩ := z _ h
  exact ⟨u,⟨(v _).mp k,c,fun n i d e => t n i _ d e rfl⟩,b⟩

end IU13B2.Dyadic.InternalTree.Loom
