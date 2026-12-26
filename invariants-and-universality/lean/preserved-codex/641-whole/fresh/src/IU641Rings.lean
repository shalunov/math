import IU641Codec
open IU16410 IU823FO
noncomputable section
namespace IU641.FO
universe u
open Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 5500
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open InvariantsUniversality.Chapter6
namespace Bands
variable {k n b i j l w z : N M}


variable {B : M.obj}

structure Radii (M : Model.{u}) (B : M.obj) : Prop where
  zero : val M B 0 = 0
  grow : ∀ z, val M B z < val M B (S z)

theorem radii {f : N M → N M → N M} (s : Step f) (inc : ∀ z a, a < f z a) :
    ∃ B, Radii M B ∧ ∀ z, val M B (S z) = f z (val M B z) := by
  have a : Inside (iter 0 f) := graph_exists (Num.iter (s:=fun _ => f)
    (Num.const _) (Num.norm (V.root M)) (s (Num.norm (V.last _).up) (Num.norm (V.last _))))
  obtain ⟨B,g⟩ := a
  refine ⟨B,⟨?_,?_⟩,?_⟩
  · rw [g.fun_eq,iter_zero _ s]
  · intro z; rw [g.fun_eq,iter_succ _ s]; exact inc _ _
  · intro z; rw [g.fun_eq,iter_succ _ s]

theorem Radii.large (h : Radii M B) (z : N M) : z ≤ val M B z := by
  apply D.ind (r:=fun z => z ≤ val M B z) _ (zle _) _ z
  · fo
  exact fun i e => Sle.mpr (llt e (h.grow i))

def Ring (B : M.obj) (z i j : N M) :=
  (val M B z ≤ i ∨ val M B z ≤ j) ∧ i < val M B (S z) ∧ j < val M B (S z)

theorem Radii.cover (h : Radii M B) (i j : N M) : ∃ z, Ring B z i j := by
  obtain ⟨z,⟨u,v⟩,m⟩ := first_exists
    (p:=fun z => i < val M B (S z) ∧ j < val M B (S z)) (by fo)
    ⟨plus i j,tll (ltS.mpr (leP _ _)) (h.large _),tll (ltS.mpr (leQ _ _)) (h.large _)⟩
  refine ⟨z,?_,u,v⟩
  rcases casesN z with rfl|⟨r,rfl⟩
  · rw [h.zero]; exact .inl (zle _)
  rcases split_lt i (val M B (S r)) with a|a
  · exact .inr ((split_lt j _).resolve_left (fun b => m r (next _) ⟨a,b⟩))
  exact .inl a

theorem Radii.before (h : Radii M B) (r : Ring B z i j)
    (u : i < val M B (S n)) (v : j < val M B (S n)) : z ≤ n := by
  apply (total _ _).resolve_right
  intro g
  have a := bmono h.grow (Sle.mpr g)
  exact r.1.elim (fun e => nlt (ll a e) u) (fun e => nlt (ll a e) v)

theorem Radii.unique (h : Radii M B) (r : Ring B z i j) (t : Ring B n i j) : z = n :=
  anti (h.before r t.2.1 t.2.2) (h.before t r.2.1 r.2.2)

theorem paint (h : Radii M B) {p : M.obj → N M → N M → N M → Prop}
    (d : ∀ {Δ : Type u} {C : Ctx M Δ} {x : Δ → M.obj} {z i j : Δ → N M},
      V C x → Num C z → Num C i → Num C j →
        D C (fun a => p (x a) (z a) (i a) (j a))) :
    ∃ F, GraphOn M F (grid M) (grid M) ∧
      ∀ x, M.mem x (grid M) → ∀ z i j, Ring B z i j →
        (digit M (read M F x) i j ↔ p x z i j) := by
  have a := generate (M:=M) (p:=fun x i j => ∃ z, Ring B z i j ∧ p x z i j) (by
    intro Δ C x i j hx hi hj
    apply D.exN
    apply D.and
    · unfold Ring; fo
    · exact d hx.up (Num.norm (V.last _)) hi.up hj.up)
  obtain ⟨F,g,t⟩ := a
  refine ⟨F,g,?_⟩
  intro x hx z i j hz
  rw [t x hx]
  exact ⟨fun ⟨u,hu,b⟩ => h.unique hu hz ▸ b, fun b => ⟨_,hz,b⟩⟩

end Bands
end IU641.FO
