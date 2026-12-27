import IU883Borel
open IU16410 IU823FO IU823FO.Machine IU882 Classical
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4200000
set_option maxRecDepth 8000
universe u
namespace IU883.Global
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {i j k l : Γ → N M} {a b : Γ → Real M} {f g : Γ → M.obj}
variable {x y z w : Real M} {p n m r s t : N M} {F G : M.obj}

variable {X Y P : Event M}

theorem Borel.left (h : Borel X) : Borel (fun i x => X (lo i) x) :=
  h.pull lo (Num.norm (V.root _)).lo

theorem Borel.right (h : Borel X) : Borel (fun i x => X (hi i) x) :=
  h.pull hi (Num.norm (V.root _)).hi

theorem Borel.relative (h : Borel X) (d : Definable P)
    (o : ∀ i x, X i x → P i x → ∃ n, ∀ y, Close x y n → X i y → P i y) :
    Borel (fun i x => X i x ∧ P i x) := by
  let U : Event M := fun i x => ∃ n, ∀ y, Close x y n → X i y → P i y
  have b : Borel U := by
    apply Borel.basic
    · intro Δ B j z m' x'
      apply D.exN
      apply D.allR
      have y' := RV.view (V.last B.up)
      exact (Causal.close_d x'.up.up y' (Num.norm (V.last B)).up).imp
        ((h.definable m'.up.up y').imp (d m'.up.up y'))
    · rintro i x ⟨n,k⟩
      exact ⟨n,fun y l => ⟨n,fun z t => k z (trans_close l t)⟩⟩
  apply (h.and b).congr
  intro i x
  exact ⟨fun ⟨t,n,k⟩ => ⟨t,k x (refl_close x n) t⟩,fun ⟨t,k⟩ => ⟨t,o i x t k⟩⟩

theorem Borel.closed (h : Borel X) (d : Definable P)
    (o : ∀ i x, X i x → ¬ P i x → ∃ n, ∀ y, Close x y n → X i y → ¬ P i y) :
    Borel (fun i x => X i x ∧ P i x) := by
  have b := h.relative (P:=fun i x => ¬ P i x) (fun a b => (d a b).neg) o
  apply (h.and b.neg).congr
  intro i x; by_cases e : X i x <;> simp [e]

abbrev Family (M : Model.{u}) := N M → Real M → Real M
structure Chart (X : Event M) (U : Family M) : Prop where
  defn : ∀ {Δ : Type u} {B : Ctx M Δ} {j : Δ → N M} {z : Δ → Real M},
    Num B j → RV B z → RV B (fun t => U (j t) (z t))
  cont : ∀ i x, X i x → ∀ n, ∃ k, ∀ y, Close x y k → X i y → Close (U i x) (U i y) n

variable {U V' : Family M}
theorem Chart.id (X : Event M) : Chart X (fun _ x => x) :=
  ⟨fun _ v => v,fun _ _ _ n => ⟨n,fun _ h _ => h⟩⟩

theorem Chart.left (d : Chart X U) : Chart (fun i x => X (lo i) x) (fun i x => U (lo i) x) :=
  ⟨fun j z => d.defn j.lo z, fun _ _ => d.cont _ _⟩

theorem Chart.right (d : Chart X U) : Chart (fun i x => X (hi i) x) (fun i x => U (hi i) x) :=
  ⟨fun j z => d.defn j.hi z, fun _ _ => d.cont _ _⟩

theorem Chart.restrict (d : Chart X U) (e : ∀ i x, Y i x → X i x) : Chart Y U := by
  refine ⟨d.defn,?_⟩
  intro i x h n
  obtain ⟨k,l⟩ := d.cont i x (e i x h) n
  exact ⟨k,fun y t b => l y t (e i y b)⟩

theorem Chart.map (d : Chart X U) {c : Real M} (h : Coded M F c) :
    Chart X (fun i x => actOn F (U i x)) := by
  refine ⟨fun j z => act_v F (d.defn j z),?_⟩
  intro i x e n
  obtain ⟨r,t⟩ := Causal.local_mod h (U i x) n
  obtain ⟨k,l⟩ := d.cont i x e r
  exact ⟨k,fun y s b => t _ (l y s b)⟩

theorem Chart.post (d : Chart X U) {c : Real M} {f : Real M → Real M}
    (h : Causal.Realization M f F c) : Chart X (fun i x => f (U i x)) := by
  have e : actOn F = f := funext fun x => by rw [actOn,h.2,view_eq]
  have t := d.map h.1
  rwa [e] at t

theorem Chart.equal (d : Chart X U) (e : Chart X V') (h : Borel X) :
    Borel (fun i x => X i x ∧ U i x = V' i x) := by
  apply h.closed
  · intro Δ B j z l' y'
    exact ((d.defn l' y').v.eq (e.defn l' y').v).congr fun _ =>
      ⟨Real.ext,congrArg Real.v⟩
  intro i x a' b'
  obtain ⟨n,t⟩ := not_forall.mp (fun k => b' (Real.by_bit k))
  obtain ⟨k,c⟩ := d.cont i x a' (S n)
  obtain ⟨l,f⟩ := e.cont i x a' (S n)
  refine ⟨plus k l,fun y r g q => t ?_⟩
  rw [c y (restrict_close r (leP _ _)) g n (next n),q,
    f y (restrict_close r (leQ _ _)) g n (next n)]

theorem Chart.closedRange (d : Chart X U) (h : Borel X) {R : M.obj} (r : ClosedRange M R) :
    Borel (fun i x => X i x ∧ M.mem (U i x).v R) := by
  apply h.closed
  · intro Δ B j z l' y'
    exact (d.defn l' y').v.mem (V.const _)
  intro i x a' b'
  obtain ⟨n,t⟩ := not_forall.mp (fun k => b' (r _ k))
  obtain ⟨k,c⟩ := d.cont i x a' n
  exact ⟨k,fun y l b m => t ⟨_,m,c y l b⟩⟩

theorem Chart.bits (d : Chart X U) (h : Borel X)
    {f : Fn M} (p' : Num (base M) (fun t => f (asN M t))) :
    Borel (fun i x => X i x ∧ M.mem (f i).v (U i x).v) := by
  apply h.relative
  · intro Δ B j z l' y'
    exact ((FnV.fixed (graph_exists (t:=f) p')).call l').v.mem (d.defn l' y').v
  intro i x a' b'
  obtain ⟨k,c⟩ := d.cont i x a' (S (f i))
  refine ⟨k,fun y l b => ?_⟩
  rwa [bit_test,← c y l b _ (next _),← bit_test]

end IU883.Global
