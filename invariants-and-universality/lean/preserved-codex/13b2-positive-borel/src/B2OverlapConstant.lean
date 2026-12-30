import B2OverlapRead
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
variable {I E G σ μ ℬ ℛ χ Z₀ Δ : V.obj}
open IU13B1.Large
variable {κ ξ₀ ν₀ Y₀ Z₁ D₂ R₀ J₀ P₀ e₀ : V.obj}
variable {N₀ : ZFCModel.{0}} {ι : Inclusion V N₀} {s₀ : N₀.obj}
variable {m z a₀ b₀ u₀ v₀ w₀ f₀ t₀ r₀ : V.obj}
open SyntaxAll
variable {f₁ f₂ g₁ g₂ n₁ n₂ a₁ a₂ b₁ b₂ m₁ m₂ p₁ p₂ : V.obj}

theorem after_position (h : V.mem i n) (m : V.mem n V.omega)
    (s : ∀ j, V.mem j V.omega → V.mem i j → (V.mem j X ↔ V.mem (V.succ j) X)) :
    V.mem n X ↔ V.mem (V.succ i) X := by
  have p : ∀ j, V.mem j V.omega → V.mem i j →
      (V.mem j X ↔ V.mem (V.succ i) X) := by
    refine V.induct (push X (push i (V.env (V.succ i))))
      (fun a => V.mem (a 2) (a 0) → (V.mem (a 0) (a 1) ↔ V.mem (a 3) (a 1)))
      (by sets16410) (fun w => (V.laws.empty_spec _ w).elim) ?_
    intro j l t u
    rcases (V.mem_succ j i).mp u with k|rfl
    · exact (s j l k).symm.trans (t k)
    exact Iff.rfl
  exact p _ m h

theorem read_real_rows (m : V.Map A V.omega (C V))
    (p : ∀ i, V.mem i V.omega → takeBits V (V.app A (V.succ i)) i (V.app A i)) :
    ∃ x, V.mem x (C V) ∧ ∀ n, V.mem n V.omega → takeBits V x n (V.app A n) := by
  obtain ⟨x,a⟩ := V.cut V.omega (V.env A)
    (fun s => ∃ j b, (∀ z, V.mem z j ↔ V.mem z (s 0) ∨ z = s 0) ∧
      V.atPair (s 1) j b ∧ V.mem (s 0) b) (by sets16410)
  have eval (i) (h : V.mem i V.omega) : V.mem i x ↔ V.mem i (V.app A (V.succ i)) := by
    rw [a]
    constructor
    · rintro ⟨_,j,b,l,e,r⟩
      have u := V.laws.ext j (V.succ i) (fun z => (l _).trans (V.mem_succ i z).symm)
      rw [←u,map_at m e]
      exact r
    exact fun g => ⟨h,_,_,fun z => V.mem_succ i z,(m.2 _ (V.laws.infinity.1.2 _ h)).2,g⟩
  refine ⟨x,(V.laws.power_spec _ _).mpr (fun _ h => ((a _).mp h).1),?_⟩
  intro n k i
  by_cases w : V.mem i n
  · have b := V.omega_ord.1 _ k _ w
    obtain ⟨X,r⟩ := V.cut V.omega (push A (V.env i))
      (fun s => ∃ v, V.atPair (s 1) (s 0) v ∧ V.mem (s 2) v) (by sets16410)
    have q (j) (e : V.mem j V.omega) : V.mem j X ↔ V.mem i (V.app A j) := by
      rw [r]
      exact ⟨fun ⟨_,_,d,f⟩ => (map_at m d).symm ▸ f,fun f => ⟨e,_,(m.2 _ e).2,f⟩⟩
    have t := after_position (X := X) w k (fun j e l =>
      (q _ e).trans (((p _ e i).trans (and_iff_right l)).trans
        (q _ (V.laws.infinity.1.2 _ e)).symm))
    rw [and_iff_right w,eval _ b,←q _ k,←q _ (V.laws.infinity.1.2 _ b)]
    exact t
  exact ⟨fun l => (w (((p n k i).mp l).1)).elim,fun l => (w l.1).elim⟩

end IU13B2.Dyadic.InternalTree.Loom
