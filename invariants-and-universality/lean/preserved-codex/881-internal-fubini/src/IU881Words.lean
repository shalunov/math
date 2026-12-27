import IU881Countable
/-! Induction on an arbitrary internal collection of binary words.
The bound is computed in the model, including for nonstandard n. -/
open IU16410 IU823FO Classical
noncomputable section
namespace IU881.Freeze
open IU881.Shift
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3600000
set_option maxRecDepth 5000
variable {Γ : Type u} {A : Ctx M Γ} {f g h : Γ → M.obj}
  {r s : Γ → Real M} {i j : Γ → N M}
variable {P Q R X Y O t w u v I J a b F H : M.obj} {k n m l : N M}


def words (n : N M) := M.power n.v

theorem in_words (n : N M) (w : M.obj) : M.mem w (words n) ↔ M.sub w n.v :=
  M.power_spec _ _

theorem cp_mono {a b c d : N M} (u : a ≤ c) (v : b ≤ d) : cp a b ≤ cp c d :=
  ll (monoL _ (monoT (ll (monoL _ u) (monoR _ v)))) (monoR _ v)

theorem stack_bound (z : Real M) (n : N M) :
    stack (bit z) n ≤ stack (fun _ => 1) n := by
  have h : Inside (M:=M) (fun _ => 1) := graph_exists (by fd)
  apply D.ind (r:=fun i => stack (bit z) i ≤ stack (fun _ => 1) i) _ _ _ n
  · obtain ⟨a,e⟩ := (bitIn z).repr
    rw [e]; unfold stack; fx
  · unfold stack
    rw [iter_zero _ (by intro Γ A i j u v; exact ((FnV.fixed (bitIn z)).call u).cp v),
      iter_zero _ (by intro Γ A i j u v; exact (Num.const _).cp v)]
    exact refl _
  · intro i ih
    rw [stack_s (bitIn _),stack_s h]
    apply cp_mono _ ih
    unfold bit; split
    · exact refl _
    · exact zle _

theorem word_ind (n : N M) {p : M.obj → Prop} (X : M.obj)
    (sub : M.sub X (words n))
    (dp : ∀ {Γ : Type u} {A : Ctx M Γ} {f : Γ → M.obj}, V A f → D A (fun t => p (f t)))
    (e : p M.empty)
    (step : ∀ W w, M.sub W X → M.mem w X → ¬ M.mem w W → p W → p (tag M W w)) :
    p X := by
  let bound := S (tab n (fun _ => 1))
  have u (t) (_ : M.mem t X) : word n t < bound :=
    ltS.mpr (cp_mono (refl n) (stack_bound (view M t) n))
  apply D.ind (r:=fun l => ∀ Y, M.sub Y X → (∀ t, M.mem t Y → word n t < l) → p Y)
    _ _ _ bound X (fun _ a => a) u
  · apply D.all; apply D.imp; · sets881
    apply D.imp
    · repeat' first | with_reducible apply wordN | fs881
    · exact dp (V.last _)
  · intro Y _ h
    have b : Y = M.empty := M.ext _ _ fun t =>
      ⟨fun v => (lt0 _ (h t v)).elim,fun v => (M.empty_spec t v).elim⟩
    rwa [b]
  · intro l ih Y v h
    by_cases has : ∃ w, M.mem w Y ∧ word n w = l
    · obtain ⟨w,hw,t⟩ := has
      let W := cut M Y (fun x => x ≠ w)
      have a (x) : M.mem x W ↔ M.mem x Y ∧ x ≠ w := mem_cut _ (by fo) _
      have b : M.sub W X := fun _ m => v _ ((a _).mp m).1
      have eq : Y = tag M W w := by
        apply M.ext; intro x
        rw [tag_mem,a]
        exact ⟨fun m => if r : x = w then .inr r else .inl ⟨m,r⟩,
          fun z => z.elim And.left (fun e => e.symm ▸ hw)⟩
      rw [eq]
      apply step _ _ b (v w hw) (fun m => ((a _).mp m).2 rfl)
      apply ih W b
      intro x hx
      obtain ⟨g,s⟩ := (a _).mp hx
      rcases ltS.mp (h _ g) with q|q
      · exact (s (word_unique ((in_words _ _).mp (sub _ (v _ g)))
          ((in_words _ _).mp (sub _ (v _ hw))) (q.trans t.symm)).2).elim
      · exact q
    · exact ih Y v (fun x hx => (ltS.mp (h _ hx)).resolve_left (fun q => has ⟨x,hx,q⟩))

end IU881.Freeze
