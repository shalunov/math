import PrefixesJoin224
open IU16410 IU823FO IU222FO Classical
noncomputable section
namespace Joined224
universe u
set_option maxHeartbeats 1800000
set_option maxRecDepth 3500
variable {M : Model.{u}} {I J a b r i H L G T U f : M.obj}

theorem spare (c : CountableIn M I) :
    ∃ J, CountableIn M J ∧ ¬ M.mem I I ∧ ∀ z, M.mem z J ↔ M.mem z I ∨ z = I := by
  have ne : ¬ M.mem I I := by
    intro h
    obtain ⟨x,hx,e⟩ := M.foundation (single M I)
      (fun v => M.empty_spec I (v ▸ ((single_mem (M:=M) (i:=I)).mpr rfl)))
    obtain rfl := single_mem.mp hx
    exact e _ h hx
  obtain ⟨f,u,e⟩ := c
  let J := M.sUnion (M.pair I (single M I))
  have j (z) : M.mem z J ↔ M.mem z I ∨ z = I := by
    rw [show J = _ from rfl,M.union_spec]
    constructor
    · rintro ⟨a,ha,h⟩
      rcases (M.pair_spec _ _ _).mp ha with rfl|rfl
      · exact .inl h
      exact .inr (single_mem.mp h)
    exact fun h => h.elim (fun l => ⟨I,(M.pair_spec _ _ _).mpr (.inl rfl),l⟩)
      (fun l => ⟨_,(M.pair_spec _ _ _).mpr (.inr rfl),single_mem.mpr l⟩)
  let n := fun x => if x = I then (0 : N M) else S (asN M (read M f x))
  have v : V (base M) (fun x => (n x).v) := by
    apply Num.v; unfold n; apply Num.cond <;> fu
  have a (x) (hx : M.mem x I) : n x = S (asN M (read M f x)) :=
    ite_eq_right (show x ≠ I from fun l => ne (l ▸ hx))
  have b : n I = 0 := ite_eq_left rfl
  refine ⟨J,⟨array M J (fun x => (n x).v),?_,?_⟩,ne,j⟩
  · intro x hx; rw [array_read (array_spec v) hx]; exact (n x).ok
  intro x y hx hy k
  rw [array_read (array_spec v) hx,array_read (array_spec v) hy] at k
  have t := N.ext k
  rcases (j _).mp hx with p|rfl <;> rcases (j _).mp hy with q|rfl
  · rw [a x p,a y q] at t
    have w (i) (h : M.mem i I) := congrArg N.v (asN_v (M:=M) ⟨_,u _ h⟩)
    exact e x y p q ((w _ p).symm.trans ((congrArg N.v (injS t)).trans (w _ q)))
  · rw [a x p,b] at t; exact (sn _ t).elim
  · rw [a y q,b] at t; exact (sn _ t.symm).elim
  rfl

theorem layoutLaw (m : FairFacts M) (c : CountableIn M I) {e : M.obj}
    (l : IU224.Layout M I e) (j : M.obj) {P : M.obj → Prop} (d : D (base M) P) :
    Typical M I P ↔ Typical M (single M j) (fun r => P (IU224.rows M I e (row M r j).v)) := by
  refine ⟨fun h => strips h l j,fun h => ?_⟩
  obtain ⟨J,cj,ne,k⟩ := spare c
  let C := IU224.Cross M I M.omega
  let inv := fun n : N M => pick (M.ordered I n.v) fun z => M.mem z C ∧ read M e z = n.v
  let a := fun n => IU224.fst M (inv n)
  let b := fun n => asN M (IU224.snd M (inv n))
  have dv {Γ : Type u} {A : Ctx M Γ} {n : Γ → N M} (v : Num A n) :
      V A (fun x => inv (n x)) := by
    unfold inv; apply V.pick; exact (V.const I).ord v.v
    fo; all_goals exact v.v.up
  have da {Γ : Type u} {A : Ctx M Γ} {n : Γ → N M} (v : Num A n) :
      V A (fun x => a (n x)) := by
    unfold a IU224.fst; apply V.pick; exact V.const _
    fo; all_goals exact (dv v).up.up
  have db {Γ : Type u} {A : Ctx M Γ} {n : Γ → N M} (v : Num A n) :
      Num A (fun x => b (n x)) := by
    unfold b IU224.snd; apply Num.norm; apply V.pick; exact V.const _
    fo; all_goals exact (dv v).up.up
  have back (x) (hx : M.mem x I) (n : N M) (q : N M)
      (t : read M e (M.ordered x n.v) = q.v) : a q = x ∧ b q = n := by
    have w := (IU224.cross_mem _ _ _ _).mpr ⟨hx,n.ok⟩
    have eq : inv q = M.ordered x n.v :=
      pick_spec (p:=fun z => M.mem z C ∧ read M e z = q.v) ⟨w,t⟩
        (fun _ v => l.2 _ _ v.1 w (v.2.trans t.symm))
    unfold a b; rw [eq,(IU224.parts _ _).1,(IU224.parts _ _).2,asN_v]; exact ⟨rfl,rfl⟩
  have spec (n) : M.mem (a n) J ∧
      (if a n = I then (b n).v else read M e (M.ordered (a n) (b n).v)) = n.v := by
    by_cases t : ∃ z, M.mem z C ∧ read M e z = n.v
    · obtain ⟨z,hz,w⟩ := t
      obtain ⟨x,hx,q,rfl⟩ := IU224.unpack hz
      obtain ⟨u,v⟩ := back x hx q n w
      rw [u,v,ite_eq_right (show x ≠ I from fun y => ne (y ▸ hx))]
      exact ⟨(k _).mpr (.inl hx),w⟩
    have eq : inv n = M.ordered I n.v := by
      unfold inv pick; split
      next y => exact (t ⟨_,y.choose_spec.1⟩).elim
      rfl
    simp only [a,b,eq,(IU224.parts _ _).1,(IU224.parts _ _).2,asN_v,ite_true,k,or_true,and_self]
  have tape (s : M.obj) : ∃ x : Real M, ∀ n : N M,
      M.mem n.v x.v ↔ M.mem (b n).v (row M s (a n)).v := by
    obtain ⟨z,u⟩ := sep M.omega (p:=fun t => M.mem (b (asN M t)).v
      (row M s (a (asN M t))).v) (by
        apply V.mem ((db (Num.norm (V.root M))).v)
        exact (RV.view ((V.const _).rd (da (Num.norm (V.root M))))).v)
    exact ⟨⟨z,fun _ hz => ((u _).mp hz).1⟩,fun n => by
      change M.mem n.v z ↔ _; rw [u,asN_v,and_iff_right n.ok]⟩
  let w := fun s => rowsOf M (single M j) fun _ => (tape s).choose
  have p : Typical M J (fun s => P (restrict M I s)) := by
    have one := sites h (J:=J) (fun _ => a) (fun _ => b) (fun _ v => da v) (fun _ v => db v)
      (fun _ n _ => (spec n).1) (by
        intro x y n q hx hy u v
        have r := (spec n).2
        rw [u,v,(spec q).2] at r
        exact ⟨(single_mem.mp hx).trans (single_mem.mp hy).symm,N.ext r.symm⟩)
      w (fun _ _ => rows_rowsOf (RV.const _)) (by
        intro s _ _ hx n
        unfold w; rw [row_rowsOf (RV.const _) hx,bit,bit,(tape s).choose_spec])
    apply one.imp
    intro s hs t
    unfold w at t; rw [row_rowsOf (RV.const _) (single_mem.mpr rfl)] at t
    have eq : IU224.rows M I e (tape s).choose.v = restrict M I s := by
      have hr := raw.mpr (IU224.rows_maps I e (tape s).choose.v)
      apply rows_eq hr (restricted _ _ _)
      intro x hx
      rw [restrict_at hx]; apply Real.by_mem; intro n
      let q : N M := ⟨_,l.1.1 _ ((IU224.cross_mem _ _ _ _).mpr ⟨hx,n.ok⟩)⟩
      obtain ⟨u,v⟩ := back _ hx n q rfl
      rw [show (row M _ x).v = _ from (array_read hr hx).symm,IU224.row_bit l _ hx]
      exact ((tape s).choose_spec q).trans (by rw [u,v])
    rwa [eq] at t
  have sub : M.sub I J := fun x hx => (k x).mpr (.inl hx)
  obtain ⟨B,v⟩ := event_set I d
  have z := (section_iff m.sections cj sub (diff_spec _ _ _)
    (P:=fun s => M.mem (restrict M I s) B) (by fc)).mp
      (p.imp (fun s _ u => (v _).mpr ⟨restricted _ _ _,u⟩))
  apply z.imp
  intro s hs u
  obtain ⟨t,_,r⟩ := realize m (tail_count cj I) u
  have eq : restrict M I (splice M J I s t) = s := by
    apply rows_eq (restricted _ _ _) hs
    intro x hx; rw [restrict_at hx,splice_at (sub _ hx),ite_eq_left hx]
  rw [eq] at r; exact ((v _).mp r).2

end Joined224
