import TreeBits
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

def Unchanged (V : ZFCModel.{0}) (U f v : V.obj) :=
  ∀ n, V.mem n U → V.sub (V.app v n) V.omega → V.mem (V.app v n) (V.app f (C V))

def BitData (V : ZFCModel.{0}) (A j : V.obj) :=
  V.mem j A ∧ (∃ X, V.Map j V.omega X ∧
    ∀ i, V.mem i V.omega → Checked V (pres V).carrier i (V.app j i)) ∧ BitOps V A j

theorem unchanged (h : Atomic W H A U f p F g forms) (ops : CheckOps V H A)
    (m : missing ∈ forms) (e : Read.Evaluation V U F R v) (b : BitData V A j) :
    Unchanged V U f v := by
  have c := h.hull.ready.candidate.slice
  obtain ⟨a₀,⟨X,k,t⟩,w⟩ := b
  intro n r y
  obtain ⟨N,d,rfl⟩ := c.d.maps.2 _ r
  obtain ⟨B,b,x⟩ := w.dense N d
  have l : DenseIn V (pres V).carrier B := by
    refine ⟨fun _ o => ((x _).mp o).1,?_⟩
    intro p u
    obtain ⟨_,s,v⟩ := decide_all N k (((pres V).valid _).mp u)
    exact ⟨_,(x _).mpr ⟨((pres V).valid _).mpr s.1,v⟩,s.2.2⟩
  obtain ⟨i,o,z⟩ := c.meets h.hull.schedule b l
  have ma := h.hull.master
  have u := row_in_filter ma.master.desc ma.rows ma.generates i o
  have g := ((x _).mp z).2
  obtain ⟨b,b₀,s⟩ := w.bits _ _ d (h.old u).1
  have eq : b = V.app v (V.app f N) := by
    apply V.laws.ext
    intro i
    rw [s]
    by_cases a : V.mem i V.omega
    · have z := c.d.hull.digits _ a
      have w := c.app_closed m k a₀ z a
      have j₀ := h.checked e ops z w (t i a)
      rw [c.d.digit a] at j₀
      have iff₀ := h.membership e w d
      rw [← j₀] at iff₀
      rw [← iff₀]
      constructor
      · rintro ⟨_,x,l,r⟩
        rw [← map_at k l] at r
        exact ⟨_,u,r⟩
      intro r
      exact ⟨a,_,(k.2 _ a).2,(g _ _ (k.2 _ a).2).resolve_right (fun no => h.contradiction no u r)⟩
    exact iff_of_false (fun h => a h.1) (fun h => a (y _ h))
  have d₀ := (V.laws.power_spec _ _).mpr y
  have j := eq ▸ b₀
  exact c.reals.mpr ⟨c.d.real d₀ j ▸ (c.d.maps.1.2 _ j).1,d₀⟩

end IU13B2.Dyadic.InternalTree
