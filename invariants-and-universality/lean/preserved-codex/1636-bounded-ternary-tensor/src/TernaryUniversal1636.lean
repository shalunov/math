import TernaryAxes1636

/-! Universality for all named binary tensors on elementary abelian
3-groups. No fixed basis, enumeration of guests or ground tensor. -/
noncomputable section
namespace IU.Model1636.Hosts.Ternary
open Binary (duo Two eta Hom local_laws on_axis hom_of Matches)
open Steps IU1631 IU1632 IU1633 IU1633.RealCount IU1645 Section
variable {A : Type} [CompleteBooleanAlgebra A] {p q : A} {T : Two A}
  {F : Operation A (Fin 2)} {r : V → RealName A} {hr : Bijection r}

structure Guest (T : Two A) (p : A) : Prop where
  laws : T.Laws p
  src : ∀ i, Elementary (T.input i) p
  dst : Elementary T.output p

theorem promote (h : Guest T p) {f : Fin 2 → Point A → Point A} {g : Point A → Point A}
    (hf : ∀ i, (T.input i).embedsBy (TG.group code) p (f i))
    (hg : T.output.embedsBy (out hr) p g) (i : Fin 2) (hq : q ≤ p)
    {x : Fin 2 → Point A} (hx : T.typed q x)
    (hb : ∀ b ≤ q, ∀ j, b ≤ fresh (h.src i) j →
      Matches T (host F hr) f g b (Function.update x i (gen (h.src i) j).val)) :
    Matches T (host F hr) f g q x := by
  let y (k : Fin 2) := f k (x k)
  let u (z : Point A) := g (T.op (Function.update x i z))
  let v (z : Point A) := (host F hr).op (Function.update y i (f i z))
  have eu (b : A) (bb : b ≤ q) : Hom (T.input i) (out hr) b u :=
    (hom_of hg (bb.trans hq)).comp (on_axis h.laws (bb.trans hq) i
      (x := x) fun k => bb.trans (hx k))
      (local_laws (h.laws.inputs i).1 (bb.trans hq)) (local_laws h.laws.out.1 (bb.trans hq))
  have ev (b : A) (bb : b ≤ q) : Hom (T.input i) (out hr) b v :=
    (on_axis (host_laws F hr) (show b ≤ ⊤ from le_top) i (x := y) fun _ => le_top).comp
      (hom_of (hf i) (bb.trans hq)) (local_laws (h.laws.inputs i).1 (bb.trans hq)) (TG.laws code _)
  have m (z : Point A) :
      (fun k => f k (Function.update x i z k)) = Function.update y i (f i z) := by
    funext k
    by_cases e : k = i
    · subst k; simp
    simp only [Function.update_of_ne e,y]
  have e := on_generators (h.src i) hq eu ev (by
    intro b bb j hj
    have a := hb b bb j hj
    unfold Matches at a
    rw [m] at a
    exact a) (hx i)
  unfold u v at e
  rw [Function.update_eq_self, show f i (x i) = y i from rfl, Function.update_eq_self] at e
  exact e

theorem extend (h : Guest T p) {f : Fin 2 → Point A → Point A} {g : Point A → Point A}
    (hf : ∀ i, (T.input i).embedsBy (TG.group code) p (f i))
    (hg : T.output.embedsBy (out hr) p g)
    (hb : ∀ b ≤ p, ∀ s : Fin 2 → V, (∀ k, b ≤ fresh (h.src k) (s k)) →
      Matches T (host F hr) f g b (fun k => (gen (h.src k) (s k)).val))
    (hq : q ≤ p) {x : Fin 2 → Point A} (hx : T.typed q x) :
    Matches T (host F hr) f g q x := by
  apply promote h hf hg 0 hq hx
  intro b bb i hi
  have bp := bb.trans hq
  have hy : T.typed b (Function.update x 0 (gen (h.src 0) i).val) := by
    intro k
    rcases (show ∀ t : Fin 2, t=0 ∨ t=1 by decide) k with rfl|rfl
    · rw [Function.update_self]; exact bp.trans (gen _ _).mem
    · rw [Function.update_of_ne one_ne_zero]; exact bb.trans (hx _)
  apply promote h hf hg 1 bp hy
  intro c cb j hj
  have e : Function.update (Function.update x 0 (gen (h.src 0) i).val) 1 (gen (h.src 1) j).val =
      fun k => (gen (h.src k) (duo i j k)).val := by
    funext k
    rcases (show ∀ t : Fin 2, t=0 ∨ t=1 by decide) k with rfl|rfl
    · rw [Function.update_of_ne zero_ne_one,Function.update_self]; rfl
    · rw [Function.update_self]; rfl
  rw [e]
  refine hb _ (cb.trans bp) _ fun k => ?_
  fin_cases k
  · exact cb.trans hi
  · exact hj

theorem universal (F : Operation A (Fin 2)) (hr : Bijection r) (h : Guest T p) :
    T.embeds (host F hr) p := by
  let g := send h.dst (colors hr)
  have hg : T.output.embedsBy (out hr) p g := embedding _ _ (independent_colors hr)
  let t (s : Fin 2 → V) := g (T.op fun k => (gen (h.src k) (s k)).val)
  obtain ⟨l,hl⟩ := F.all (fun s => realOfColor r (t s))
  let a (k : Fin 2) (i : V) := reindex r hr (l k i)
  have ha (k : Fin 2) (i : V) : realOfColor r (a k i) = l k i :=
    by
      funext n
      refine by_cases_index (a k i) fun j => ?_
      exact (realOfColor_at r _ j le_rfl n).trans
        ((RealCount.below.mp (show (a k i).piece j ≤ RealCount.coincide (l k i) (r j) from le_rfl)) n).symm
  let f (k : Fin 2) := send (h.src k) (labels (a k))
  have hf (k : Fin 2) : (T.input k).embedsBy (TG.group code) p (f k) :=
    embedding _ _ (independent_labels _)
  refine ⟨f,g,hf,hg,fun _ hq _ hx => extend h hf hg ?_ hq hx⟩
  intro b bp s hs
  have e (k : Fin 2) : b ≤ (f k (gen (h.src k) (s k)).val).agree (tag (a k) (s k)).val := by
    have eq := read_generator (h.src k) (labels (a k)) (s k) bp (hs k)
    rwa [labels_basis] at eq
  refine Test.trans ?_ (rev (app_congr F hr (e 0) (e 1)))
  change b ≤ (t s).agree _
  have ht : (out hr).has b (t s) := hg.1 _ bp _ (h.laws.mem _ bp _
    (fun k => bp.trans (gen (h.src k) (s k)).mem))
  rw [matchY hr ht (app_mem F hr _ _ _),app_label,ha,ha,eta (fun k => l k (s k))]
  exact congrArg (fun z => mask b (asY z)) (hl s)

end IU.Model1636.Hosts.Ternary
