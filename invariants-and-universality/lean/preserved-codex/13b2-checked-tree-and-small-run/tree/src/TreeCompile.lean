import TreeChecked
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

def Matrix (V : ZFCModel.{0}) (E P Q j N Y : V.obj) :=
  ∀ x t, V.mem x Q → V.mem t P →
    (V.atPair Y x t ↔ ∃ u, V.atPair j x u ∧ Seek V E t u N)

theorem dMatrix (V : ZFCModel.{0}) (E P Q j N Y : Nat) :
    V.D (fun s => Matrix V (s E) (s P) (s Q) (s j) (s N) (s Y)) := by
  unfold Matrix
  repeat first | apply dSeek | apply D.iff | apply D.every | apply D.some | apply D.both
               | apply D.atom | apply D.atPair | apply D.imp

def Compiler (W : Stock V) (j A : V.obj) :=
  ∀ N, V.mem N A → ∃ Y, V.mem Y A ∧ Matrix V (pres V).edges (pres V).carrier W.Q j N Y

theorem compile (W : Stock V) (j : V.obj) (h : Universe V k χ H)
    (p : V.mem (pres V).carrier H) (q : V.mem W.Q H) : Enough V H (Compiler W j) := by
  obtain ⟨T,t⟩ := V.cartesian H H
  obtain ⟨_,r⟩ := V.relate T H
    (push (pres V).edges (push (pres V).carrier (push W.Q (V.env j))))
    (fun e => ∃ n, e 0 = V.ordered n n ∧ Matrix V (e 2) (e 3) (e 4) (e 5) n (e 1))
    (by apply D.some; apply D.both; apply D.orderedEq; apply dMatrix)
  apply (collect t r).apply
  intro A _ g N m
  obtain ⟨Y,b⟩ := V.relate W.Q (pres V).carrier (push j (push (pres V).edges (V.env N)))
    (fun e => ∃ u, V.atPair (e 2) (e 0) u ∧ Seek V (e 3) (e 1) u (e 4))
    (by apply D.some; apply D.both; apply D.atPair; apply dSeek)
  obtain ⟨_,v⟩ := V.cartesian W.Q (pres V).carrier
  have l : V.mem Y H := h.subset (small_product h q p v) (fun _ z => (v _).mpr (b.1 _ z))
  obtain ⟨_,w,n,e,k⟩ := g _ _ m m ⟨_,l,N,rfl,b.2⟩
  obtain rfl := (ordered_inj (M := V) e).1
  exact ⟨_,w,k⟩

structure Library (W : Stock V) (H A : V.obj) : Prop where
  atom : Criteria V H A
  ground : CheckOps V H A
  name : ∃ Y j, V.mem j A ∧ V.Map j W.Q Y ∧
    (∀ x, V.mem x W.Q → Checked V (pres V).carrier x (V.app j x)) ∧ Compiler W j A

theorem translate (h : Atomic W H A U f p F g forms) (ops : Library W H A)
    (m : missing ∈ forms) (e : Read.Evaluation V U F R v) (n : V.mem N A)
    (s : V.sub (V.app v (V.app f N)) (V.app f W.Q)) :
    ∃ Y, V.mem Y A ∧ ReadsTable V (V.app f W.Q) (V.app f Y) F (V.app v (V.app f N)) := by
  obtain ⟨_,j,z,b,d,r⟩ := ops.name
  obtain ⟨Y,y,l⟩ := r N n
  obtain ⟨B,w⟩ := tables V (V.app f W.Q) (V.app f Y) F
  have c := h.hull.ready.candidate
  have u := c.slice
  have eq : V.app v (V.app f N) = B := by
    apply V.laws.ext
    intro q
    by_cases k : V.mem q (V.app f W.Q)
    · obtain ⟨a,i⟩ := (u.d.stock W c.second).mp k
      have o := u.app_closed m b z i a
      have t := h.checked e ops.ground i o (d _ a)
      rw [u.d.second (W := W) a i] at t
      rw [h.hull.lookup y w a i]
      apply Iff.trans (b := Found V (pres V).edges F (V.app j q) N)
      · rw [h.membership e o n,← t]
      refine exists_congr fun t => and_congr_right fun r => ?_
      rw [l _ _ a (((pres V).valid _).mpr (h.old r).2)]
      exact ⟨fun w => ⟨_,(b.2 _ a).2,w⟩,fun ⟨_,k,w⟩ => (map_at b k).symm ▸ w⟩
    exact iff_of_false (fun d => k (s _ d)) (fun d => k (((w _).mp d).1))
  exact ⟨Y,y,eq.symm ▸ w⟩

end IU13B2.Dyadic.InternalTree
