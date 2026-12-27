import IU863Agenda
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option maxRecDepth 4800

open IU16410 IU823FO IU821FO Classical
noncomputable section
namespace IU863.Labels
universe u
variable {M : Model.{u}}
variable {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M}
variable {x y z : Γ → Real M} {f g : Γ → M.obj}

namespace Search
variable {o a b : Fn M} {P Q : N M → Prop} {R : (N M → Prop) → N M → Prop}

theorem Pos.unfold (h : Pos o R) (z : N M) :
    Pos.Provable R z ↔ ∃ w, R (Pos.Provable R) (cp z w) := by
  let p := fun z => Pos.Provable R z ∧ ∃ w, R (Pos.Provable R) (cp z w)
  have u (x) : R (Pos.Provable R) x ↔ ∃ n, R (Found (agenda R n)) x := by
    constructor
    · exact h.approx _ h.computable.1 h.growing _
    rintro ⟨n,d⟩
    exact h.mono _ _ (fun i e => ⟨n,e⟩) _ d
  have v : LocalPred M p := by
    intro Γ A i d
    apply D.and (h.endForm d); apply D.exN
    let b := d.up.cp (Num.norm (V.last A))
    exact (D.exN (r:=fun a n => R (Found (agenda R n)) (cp (i a.1) (asN M a.2)))
      (h.form ((FnV.fixed h.computable.1).call (Num.norm (V.last A.up))) b.up)).congr
        (fun _ => (u _).symm)
  constructor
  · intro e
    refine (h.elim v (fun i f => ?_) _ e).2
    have t := h.mono _ _ (fun _ w => w.1) _ f
    exact ⟨h.insert t,hi i,by rw [Masking.coords]; exact t⟩
  rintro ⟨w,d⟩
  simpa only [lo_cp] using h.insert d

theorem Pos.output (h : Pos o R) {v : N M → N M → N M} {f : Fn M}
    (d : Computes o (fun i => v (lo i) (hi i)))
    (e : ∀ x y, Pos.Provable R (v x y) ↔ f x = y) :
    Computes o f := by
  have u := foundTest (h.computable.ap Computes.ident.right.right)
    (d.ap (Computes.ident.left.pair Computes.ident.right.left))
  let g := fun i : N M =>
    sign M (Found (agenda R (hi (hi i))) (v (lo i) (lo (hi i))))
  have c : Computes o g := by
    unfold g; unfold Test at u
    simpa only [lo_cp,hi_cp] using u
  have l (i : N M) : ∃ j, g (cp i j) = 0 := by
    obtain ⟨n,k⟩ := (e i _).mpr rfl
    exact ⟨cp (f i) n,by simp only [g,hi_cp,lo_cp,sign_iff]; exact k⟩
  have s (i : N M) := Machine.least (P:=fun n => g (cp i n) = 0)
    (((FnV.fixed c.1).call ((Num.const i).cp (Num.norm (V.root M)))).eq (Num.const _)) (l i)
  let b := fun i => (s i).choose
  have t : Computes o b := c.search (fun i => (s i).choose_spec)
  apply t.left.cong
  intro i
  have y : g (cp i (b i)) = 0 := (s i).choose_spec.1
  simp only [g,lo_cp,hi_cp,sign_iff] at y
  exact ((e _ _).mp ⟨_,y⟩).symm

theorem Pos.eq (d : Computes o a) (e : Computes o b) :
    Pos o (fun _ i => a i = b i) := Pos.base (Test.eq d e)
theorem Pos.ne (d : Computes o a) (e : Computes o b) :
    Pos o (fun _ i => a i ≠ b i) := Pos.base (Test.eq d e).neg
theorem Pos.lt (d : Computes o a) (e : Computes o b) :
    Pos o (fun _ i => a i < b i) := Pos.base (Test.lt d e)
theorem Pos.pull (h : Pos o R) (d : Computes o a) :
    Pos o (fun p i => R p (a i)) :=
  ⟨h.run Computes.ident.left (d.ap Computes.ident.right),
    fun p q g _ => h.mono p q g _,fun u c m _ => h.approx u c m _⟩

def rewind (w n : N M) := iter w (fun _ t => lo t) n
def codeAt (code j : N M) := hi (rewind (hi (hi code)) (cut (pred (lo code)) j))
theorem code_comp (d : Computes o a) (e : Computes o b) :
    Computes o (fun i => codeAt (a i) (b i)) :=
  (Computes.loop (s:=fun _ _ t => lo t)
    (d.left.prev.cut e) d.right.right Computes.ident.right.right.left).right

theorem rewind_s (w n : N M) : rewind w (S n) = rewind (lo w) n := by
  have t : Step (M:=M) (fun _ x => lo x) := fun _ h => h.lo
  apply D.ind (r:=fun k => rewind w (S k) = rewind (lo w) k) _ _ _ n
  · unfold rewind; fx
  · unfold rewind; rw [iter_succ _ t,iter_zero _ t,iter_zero _ t]
  intro i h; unfold rewind at *; rw [iter_succ _ t,iter_succ (lo w) t,h]

theorem code_pack (P : M.obj) (n k j : N M) (l : j < n) :
    codeAt (cp n (cp k (pack M P n))) j = val M P j := by
  simp only [codeAt,lo_cp,hi_cp]
  apply D.ind (r:=fun n => j < n →
    hi (rewind (pack M P n) (cut (pred n) j)) = val M P j) _ (fun h => (lt0 _ h).elim) _ n l
  · unfold pack rewind; fx
  intro i h d
  rw [pack_step,pred_s]
  rcases ltS.mp d with rfl|f
  · rw [(cut_le _ _).mpr (refl _),rewind,
      iter_zero _ (s:=fun _ x => lo x) (fun _ h => h.lo),hi_cp]
  rw [cutstep f,rewind_s,lo_cp]
  exact h f

end Search

end IU863.Labels
end
