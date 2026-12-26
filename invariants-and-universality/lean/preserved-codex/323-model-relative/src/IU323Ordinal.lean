import IU323Size
open IU16410 IU823FO Classical
noncomputable section
namespace IU323
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {a b c : M.obj} {f g : Γ → M.obj}
set_option maxHeartbeats 1500000
set_option maxRecDepth 3500

theorem vSize (d : V A f) (e : V A g) : D A (fun z => Size M (f z) (g z)) := by
  unfold Size GraphOn Into
  fo

theorem vc (d : V A f) : D A (fun z => Alternatives M (f z)) := by
  unfold Alternatives FiniteIn Count
  repeat' first | with_reducible apply vSize | fo1

theorem sizeOf {F : M.obj → M.obj} (d : V (base M) F) (i : Into M a b F)
    (q : ∀ y, M.mem y b → ∃ x, M.mem x a ∧ F x = y) : Size M a b := by
  obtain ⟨s,h⟩ := graph a d
  refine ⟨s,fun t => (h t).trans (exists_congr fun x => and_congr_right fun hx => ?_),
    ⟨fun x hx => ?_,fun x y hx hy e => ?_⟩,fun y hy => ?_⟩
  · rw [h.rd hx]
  · rw [h.rd hx]; exact i.1 x hx
  · exact i.2 x y hx hy ((h.rd hx).symm.trans (e.trans (h.rd hy)))
  · obtain ⟨x,hx,rfl⟩ := q _ hy
    exact ⟨x,hx,h.rd hx⟩

theorem appendSize {x : M.obj} {m : N M} (i : Size M a m.v)
    (n : ¬ M.mem x a) (e : ∀ y, M.mem y b ↔ M.mem y a ∨ y = x) : Size M b (S m).v := by
  obtain ⟨s,_,⟨u,v⟩,q⟩ := i
  have mbr (y : M.obj) : M.mem y (S m).v ↔ M.mem y m.v ∨ y = m.v := by
    change M.mem y (un M m.v (M.pair m.v m.v)) ↔ _
    rw [memUn,M.pair_spec,or_self]
  apply sizeOf (F:=fun z => if z = x then m.v else read M s z) (by apply V.ite <;> fo)
  · constructor
    · intro y hy
      dsimp only
      apply (mbr _ |>.mpr)
      split
      · exact .inr rfl
      next k => exact .inl (u _ ((e _).mp hy |>.resolve_right k))
    · intro y z hy hz w
      dsimp only at w
      split at w <;> split at w
      next p r => exact p.trans r.symm
      next _ k =>
        have j := u _ ((e _).mp hz |>.resolve_right k)
        exact (ir m (show M.mem m.v m.v from w.symm ▸ j)).elim
      next k _ =>
        have j := u _ ((e _).mp hy |>.resolve_right k)
        exact (ir m (show M.mem m.v m.v from w ▸ j)).elim
      next k l => exact v _ _ ((e _).mp hy |>.resolve_right k) ((e _).mp hz |>.resolve_right l) w
  · intro y hy
    rcases (mbr _).mp hy with h|rfl
    · obtain ⟨z,hz,rfl⟩ := q _ h
      exact ⟨z,(e _).mpr (.inl hz),ite_eq_right (fun j : z = x => n (j ▸ hz))⟩
    · exact ⟨x,(e _).mpr (.inr rfl),ite_eq_left rfl⟩

theorem ordinalSize (u : FiniteIn M a) : ∃ m : N M, Size M a m.v := by
  obtain ⟨n,s,hs⟩ := u
  let covers := fun (n : N M) z => ∀ x, M.mem x z → ∃ i : N M, i < n ∧ read M s i.v = x
  have h : ∀ n : N M, ∀ z, covers n z → ∃ m : N M, Size M z m.v := by
    apply D.ind
    · unfold covers; repeat' first | with_reducible apply vSize | fo1
    · intro z hz
      have bad (x : M.obj) (hx : M.mem x z) : False := by
        obtain ⟨i,h,_⟩ := hz _ hx
        exact lt0 i h
      exact ⟨0,sizeOf (V.root M) ⟨fun x hx => (bad x hx).elim,fun _ _ _ _ e => e⟩
        (fun _ hy => (M.empty_spec _ hy).elim)⟩
    · intro k ih z hz
      let r := read M s k.v
      obtain ⟨w,hw⟩ := sep (M:=M) z (p:=fun x => x ≠ r) (by fo)
      have cw : covers k w := by
        intro x hx
        obtain ⟨h1,h2⟩ := (hw x).mp hx
        obtain ⟨i,hi,d⟩ := hz x h1
        rcases ltS.mp hi with rfl|hi
        · exact (h2 d.symm).elim
        · exact ⟨_,hi,d⟩
      obtain ⟨m,d⟩ := ih _ cw
      by_cases e : M.mem r z
      · refine ⟨S m,appendSize (x:=r) d (fun hx => ((hw _).mp hx).2 rfl) ?_⟩
        intro y
        rw [hw]; by_cases l : y = r <;> simp [l,e]
      · have wq : z = w := M.ext _ _ fun x => by
          rw [hw]; exact ⟨fun j => ⟨j,fun l => e (l ▸ j)⟩,And.left⟩
        rw [wq]; exact ⟨m,d⟩
  exact h n _ hs

end IU323
