import MarkCouple
namespace IU872.ZF.ZFAD
universe u
variable {V : Type u} {E : V → V → Prop} (z : ZFAD E)
set_option maxHeartbeats 5000000
noncomputable section
open Ops.Model
variable {D q L b f g W F R P A B C X Y H G J U S T : V}
variable {i j k n m l a x y t r u v w s p e : V}

/-- An internally uncountable fiber of an internal countable partition.
The choices in the contrapositive are choices of coded tape lists. -/
theorem mark_big_fiber (sub : z.ops.Sub A z.model.tape) (big : ¬ z.ops.Countable A)
    (ff : z.ops.IsFun f A z.ops.N) :
    ∃ i B, E i z.ops.N ∧ ¬ z.ops.Countable B ∧
      ∀ x, E x B ↔ E x A ∧ z.ops.App f x i := by
  apply Classical.byContradiction
  intro fail
  apply big
  apply z.mark_fiber_union sub (z.model.sub_count (I:=z.ops.N) (fun _ e => e)) ff
  intro i hi
  obtain ⟨B,be⟩ := z.model.sep A (fun x => z.ops.App f x i) (by zf_form)
  exact ⟨B,Classical.byContradiction (fun b => fail ⟨i,B,hi,b,be⟩),be⟩

/-- One point of condensation works at every internal length. No
external second countability of the model is used. -/
theorem mark_cluster (sub : z.ops.Sub A z.model.tape) (big : ¬ z.ops.Countable A) :
    ∃ x, E x A ∧ ∀ n, E n z.ops.N → ∃ Y, ¬ z.ops.Countable Y ∧
      ∀ y, E y Y ↔ E y A ∧ z.ops.Same n x y := by
  let M := z.ops
  let h := z.model
  let p := fun x c => ∃ n j Y, M.E n M.N ∧ h.Label n x j ∧ M.Enc h.pairTable n j c ∧
    M.Countable Y ∧ ∀ y, M.E y Y ↔ M.E y A ∧ M.Same n x y
  have test (x) (hx : E x A) (no : ¬ ∃ c, E c M.N ∧ p x c)
      (n) (hn : E n M.N) : ∃ Y, ¬ M.Countable Y ∧ ∀ y, E y Y ↔ E y A ∧ M.Same n x y := by
    obtain ⟨Y,ye⟩ := h.sep A (fun y => M.Same n x y) (by unfold Ops.Same; zf_form)
    obtain ⟨j,hj,a⟩ := h.label_exists hn (sub _ hx)
    obtain ⟨c,hc,t,_⟩ := h.pair_table_total hn hj
    exact ⟨Y,fun e => no ⟨c,hc,n,j,Y,hn,a,t,e,ye⟩,ye⟩
  apply Classical.byContradiction
  intro bad
  obtain ⟨f,ff,m⟩ := h.least_map A p
    (by unfold p Label DigitsRel Ops.Countable Ops.Injects Ops.IsFun Ops.Enc Ops.Same; zf_form)
    (fun x hx => Classical.byContradiction fun no => bad ⟨x,hx,test x hx no⟩)
  obtain ⟨i,B,_,large,be⟩ := z.mark_big_fiber sub big ff
  have ne : ∃ x, E x B := Classical.byContradiction fun e =>
    large (h.sub_count (fun _ b => (e ⟨_,b⟩).elim))
  obtain ⟨x,hx⟩ := ne
  obtain ⟨xa,xi⟩ := (be x).mp hx
  obtain ⟨n,j,Y,_,u,e,cy,ye⟩ := (m _ _ xi).1
  apply large
  apply h.mark_count_sub _ cy
  intro y hy
  obtain ⟨ya,yi⟩ := (be y).mp hy
  obtain ⟨l,k,Z,_,v,d,_⟩ := (m _ _ yi).1
  obtain ⟨rfl,rfl⟩ := h.enc_inj e d
  exact (ye _).mpr ⟨ya,h.label_same (sub _ xa) (sub _ ya) u v⟩

end
end IU872.ZF.ZFAD
