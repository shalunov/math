import IU633Arithmetic
open IU16410 IU823FO IU823FO.Machine Classical
noncomputable section
namespace IU633FO
universe u
variable {M : Model.{u}} {K X Y Z b x J g : M.obj}
set_option maxHeartbeats 2000000
set_option maxRecDepth 3500

def atIndex (M : Model.{u}) (g x : M.obj) :=
  pick 0 (Smallest (fun n : N M => M.mem x (back M g n.v)))
theorem indexDef (g : M.obj) : Num (base M) (fun x => atIndex M g x) := by
  unfold atIndex
  apply Num.pick
  unfold Smallest
  repeat' first | with_reducible apply backDef | fo1

theorem inIndex (eg : (model M).emb g J M.omega) (hx : M.mem x (M.sUnion J)) :
    M.mem (back M g (atIndex M g x).v) J ∧ M.mem x (back M g (atIndex M g x).v) := by
  obtain ⟨Y,hY,xy⟩ := (M.union_spec _ _).mp hx
  obtain ⟨i,hi,t⟩ := eg.1.2.2 Y hY
  obtain ⟨j,h⟩ := least (P:=fun n : N M => M.mem x (back M g n.v))
    ((V.const _).mem (backDef _ (Num.norm (V.root _)).v))
    ⟨⟨i,hi⟩,by change M.mem x (back M g i); rw [recover eg t]; exact xy⟩
  unfold atIndex
  rw [pick_spec h (fun _ k => k.eq h)]
  rcases back_or eg j.v with l|l
  · exact (M.empty_spec x (l ▸ h.1)).elim
  exact ⟨l.1,h.1⟩

theorem boundUnion (k : (model M).ordinal K) (o : M.mem M.omega K)
    (c : (model M).count M.omega J) (t : M.mem b K)
    (r : ∀ X, M.mem X J → M.sub X K ∧ embedsOrder M X b) : small M K (M.sUnion J) := by
  obtain ⟨g,eg⟩ := c
  let L := membership M
  let B x := back M g (atIndex M g x).v
  have h {x} (hx : M.mem x (M.sUnion J)) : M.mem (B x) J ∧ M.mem x (B x) := inIndex eg hx
  have p {x} (hx : M.mem x (M.sUnion J)) : L.placed (B x) b x :=
    fitOrder (r _ (h hx).1).2 (h hx).2
  have kb := ordBelow k t
  have v : V (base M) B := backDef _ (indexDef g).v
  obtain ⟨f,hf,_⟩ := formEmb (X:=M.sUnion J) (Y:=cart M M.omega b)
    ((indexDef g).v.ord (L.posDef v b (V.root M))) (by
      intro x hx
      exact (cart_spec (M:=M) _ _ _).mpr ⟨_,_,rfl,N.ok _,(L.spec kb (p hx)).1⟩) (by
      intro x y hx hy e
      obtain ⟨i,a⟩ := op_inj (M:=M) e
      have w : B x = B y := congrArg (back M g) i
      rw [w] at a
      apply Rel.inj (subOrder k (r _ (h hy).1).1) kb _ (h hy).2 _ (p hy) a
      · rw [← w]; exact (h hx).2
      · rw [← w]; exact p hx)
  exact narrow k o t ⟨f,hf⟩

theorem arithmetic (k : (model M).ordinal K) (o : M.mem M.omega K)
    (card : ∀ a, M.mem a K → ¬ (model M).full K a) : Arithmetic M K := by
  refine ⟨k,o,?_,fun _ s => shortOf k s,?_,fun _ _ => boundUnion k o⟩
  · rintro ⟨b,hb,e⟩
    exact card b hb (subFull (k.1 _ hb).1 e)
  · rintro D X h s ⟨b,hb,e⟩
    have p {x} (hx : M.mem x X) := fitOrder e hx
    have kb := ordBelow k hb
    let L := membership M
    obtain ⟨f,hf,_⟩ := formEmb (X:=X) (Y:=b) (L.posDef (V.const X) b (V.root M))
      (fun _ t => (L.spec kb (p t)).1)
      (fun _ _ u v => Rel.inj (subOrder k s) kb u v (p u) (p v))
    exact narrow k o hb (prodInto h ⟨f,hf⟩)
end IU633FO
