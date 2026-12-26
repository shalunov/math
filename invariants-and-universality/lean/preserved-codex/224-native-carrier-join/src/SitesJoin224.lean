import RowsJoin224
open IU16410 IU823FO IU222FO Classical
noncomputable section
namespace Joined224
universe u
set_option maxHeartbeats 1800000
set_option maxRecDepth 3500
variable {M : Model.{u}} {I J a b r i H L G T U f : M.obj}

theorem sites {P : M.obj → Prop} (h : Typical M I P)
    (g : M.obj → N M → M.obj) (q : M.obj → N M → N M)
    (dg : ∀ {Γ : Type u} {A : Ctx M Γ} {x n}, V A x → Num A n →
      V A (fun z => g (x z) (n z)))
    (dq : ∀ {Γ : Type u} {A : Ctx M Γ} {x n}, V A x → Num A n →
      Num A (fun z => q (x z) (n z)))
    (sub : ∀ x n, M.mem x I → M.mem (g x n) J)
    (inj : ∀ x y n m, M.mem x I → M.mem y I → g x n = g y m →
      q x n = q y m → x = y ∧ n = m)
    (w : M.obj → M.obj) (hw : ∀ s, Rows M J s → Rows M I (w s))
    (e : ∀ s, Rows M J s → ∀ x, M.mem x I → ∀ n,
      bit (row M (w s) x) n = bit (row M s (g x n)) (q x n)) :
    Typical M J (fun s => P (w s)) := by
  intro k
  obtain ⟨A,l,b,v,t,X,p,d,c⟩ := h k
  obtain ⟨v',hv⟩ := seq_exists M (f:=fun j => g (read M v j.v) (val M t j))
    (by apply dg <;> fu)
  obtain ⟨t',ht⟩ := seq_exists M (f:=fun j => (q (read M v j.v) (val M t j)).v)
    (by apply Num.v; apply dq <;> fu)
  have a (j) : val M t' j = q (read M v j.v) (val M t j) := by rw [val,ht,asN_v]
  refine ⟨A,l,b,v',t',X,p,fun j hj => ⟨?_,?_⟩,?_⟩
  · intro z hz; rw [hv]; exact sub _ _ ((d _ hj).1 _ hz)
  · intro z y hz hy i₁ i₂
    rw [hv,hv] at i₁
    rw [a,a] at i₂
    obtain ⟨u,v₀⟩ := inj _ _ _ _ ((d _ hj).1 z hz) ((d _ hj).1 y hy) i₁ i₂
    exact (d _ hj).2 _ _ hz hy u v₀
  intro s hs bad
  obtain ⟨j,hj,bj⟩ := c _ (hw s hs) bad
  exact ⟨j,hj,fun z hz => by
    rw [hv,a,← e s hs _ ((d _ hj).1 z hz)]; exact bj z hz⟩

theorem pullRows {P : M.obj → Prop} (h : Typical M I P)
    (hf : IU224.Maps M I J f)
    (inj : ∀ x y, M.mem x I → M.mem y I → read M f x = read M f y → x = y) :
    Typical M J (fun r => P (IU224.along M I f r)) := by
  apply sites h (fun x _ => read M f x) (fun _ n => n)
    (fun u _ => (V.const _).rd u) (fun _ v => v) (fun x _ => hf.1 x)
    (fun x y _ _ u v e z => ⟨inj x y u v e,z⟩)
  · intro s hs
    intro z
    rw [IU224.along,IU224.graph_iff _ ((V.const s).rd ((V.const f).rd (V.root _)))]
    exact exists_congr fun x => and_congr_right fun hx => by
      simp only [IU222FO.row,IU224.lookup ((V.const s).rd ((V.const f).rd (V.root _))) hx,
        (valid ((raw.mp hs).1 _ (hf.1 x hx))).1]
  intro s _ x hx n
  unfold IU222FO.row
  rw [IU224.along_read _ _ hx]

theorem strips {P : M.obj → Prop} (h : Typical M I P) {e : M.obj}
    (l : IU224.Layout M I e) (j : M.obj) :
    Typical M (single M j) (fun r => P (IU224.rows M I e (row M r j).v)) := by
  let key := fun i (n : N M) => read M e (M.ordered i n.v)
  have ok (x) (hx : M.mem x I) (n : N M) := (IU224.cross_mem _ _ _ _).mpr ⟨hx,n.ok⟩
  have rd (x) (hx : M.mem x I) (n : N M) :
      (asN M (key x n)).v = key x n :=
    congrArg N.v (asN_v (M:=M) ⟨_,l.1.1 _ (ok _ hx n)⟩)
  apply sites h (fun _ _ => j) (fun x n => asN M (key x n)) (fun _ _ => V.const _)
    (fun u v => Num.norm ((V.const _).rd (u.ord v.v)))
    (fun _ _ _ => single_mem.mpr rfl) _
    (hw:=fun _ _ => raw.mpr (IU224.rows_maps _ _ _))
  · intro s _ x hx n
    let y := row M s j
    have r := raw.mpr (IU224.rows_maps I e y.v)
    unfold bit
    rw [show (row M _ x).v = _ from (array_read r hx).symm,rd x hx]
    rw [IU224.row_bit l y hx n]
  · intro x y n m hx hy _ u
    have v := congrArg N.v u
    rw [rd x hx,rd y hy] at v
    obtain ⟨p,q⟩ := op_inj (M:=M) (l.2 _ _ (ok _ hx n) (ok _ hy m) v)
    exact ⟨p,N.ext q⟩

end Joined224
