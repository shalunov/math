import IU641Fork
open IU16410 IU823FO
noncomputable section
namespace IU641.FO
universe u
open Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 5500
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}

open TailLift
namespace Trio
variable {F X Y : M.obj} {p q k l a b i j r d n : N M} {x y z : M.obj}

variable {e : N M}

/-- All coordinates except the prescribed one follow the same
alternative. Each keeps the earlier head belonging to that coordinate. -/
def Mixed (F : M.obj) (p e : N M) (x y X : M.obj) :=
  ∀ i, i < threeN M → arr M X i =
    if i = e then arr M (out F p x) i else arr M (out F p y) i

theorem Mixed.row (m : Mixed F p e x y X) (h : Sound F p) (f : Fork F p j x y z)
    (hr : L p ≤ r) (hi : i < threeN M) :
    read M (arr M X i) r.v =
      if i = e then read M (read M F x) r.v else read M (read M F y) r.v := by
  rw [m i hi]
  split
  · exact (h _ f.1).1 _ hi _ hr
  · exact (h _ f.2.1).1 _ hi _ hr

theorem Mixed.tail (m : Mixed F p e x y X) (h : Sound F p) (f : Fork F p j x y z)
    (hj : L p ≤ j) (hi : i < threeN M) :
    TailFrom M (S j) (arr M X i) (read M F z) := by
  intro r hr
  rw [m.row h f (ll hj (le_of_lt (Sle.mp hr))) hi]
  split
  · exact f.2.2.1 _ hr
  · exact f.2.2.2.1 _ hr

theorem Mixed.same (m : Mixed F p e x y X) (h : Sound F p) (f : Fork F p j x y z) :
    Same (sample F p) X (L p) (depth p) := by
  intro i hi r hr b hb
  rw [m i hi]
  split
  · exact (h _ f.1).2.2 i hi r hr b hb
  · exact (h _ f.2.1).2.2 i hi r hr b hb

theorem Mixed.flat (m : Mixed F p e x y X) (h : Sound F p) (f : Fork F p j x y z)
    (hj : L p ≤ j) (hr : L p ≤ r) : Flat X r (depth p) := by
  rintro b hb ⟨i,t,hi,ht,ne⟩
  apply ne
  unfold digit
  rcases split_lt r (S j) with v|v
  · rw [m.row h f hr hi,m.row h f hr ht]
    split <;> split
    · rfl
    · exact f.2.2.2.2.2 _ _ v hb
    · exact (f.2.2.2.2.2 _ _ v hb).symm
    · rfl
  rw [m.tail h f hj hi _ v,m.tail h f hj ht _ v]

theorem Mixed.old (m : Mixed F p e x y X) (h : Sound F p) (f : Fork F p j x y z)
    (hj : L p ≤ j) (hd : d < depth p) :
    Record M X i r d ↔ Record M (sample F p) i r d := by
  rcases split_lt r (L p) with l|l
  · exact ⟨(m.same h f).symm.carry l hd,(m.same h f).carry l hd⟩
  refine iff_of_false (fun a => m.flat h f hj l d hd (record_diff a)) ?_
  intro a
  obtain ⟨u,v,hu,hv,ne⟩ := record_diff a
  have b := (h _ (hub_mem p)).1
  unfold digit sample at ne
  rw [b _ hu _ l,b _ hv _ l] at ne
  exact ne Iff.rfl

theorem Mixed.label (m : Mixed F p e x y X) (h : Sound F p) (f : Fork F p j x y z)
    (hd : depth p ≤ d) (a : Record M X i r d) : i = e := by
  apply Classical.byContradiction
  intro ne
  obtain ⟨ht,ti,te⟩ := third_spec i e
  have different := (a.2 _ ht ti).2
  rcases split_lt r (L p) with l|l
  · have no : Flat (out F p y) r (depth p) := by
      intro b hb g
      have same := (h _ f.2.1).2.2.symm.trans (m.same h f)
      exact record_flat a _ (tll hb hd) (same.diff l hb g)
    rw [m _ a.1,m _ ht,ite_eq_right ne,ite_eq_right te] at different
    exact (h _ f.2.1).2.1 r l no d ⟨_,_,a.1,ht,different⟩
  · unfold digit at different
    rw [m.row h f l a.1,m.row h f l ht,ite_eq_right ne,ite_eq_right te] at different
    exact different Iff.rfl

theorem Mixed.new (m : Mixed F p e x y X) (h : Sound F p) (f : Fork F p j x y z)
    (hj : L p ≤ j) (he : e < threeN M) (red : Reduction1 M F) (t : Settled X (S j) b) :
    ∃ d, depth p ≤ d ∧ d < b ∧ Record M X e j d := by
  obtain ⟨v,g⟩ := real_disagreement (((space_spec _ _ _).mp (red.1.2 _ f.1.1)).2 _)
    (((space_spec _ _ _).mp (red.1.2 _ f.2.1.1)).2 _) f.2.2.2.2.1
  obtain ⟨d,nd,min⟩ := first_exists
    (p:=fun d => ¬ (digit M (read M F x) j d ↔ digit M (read M F y) j d))
    (by unfold digit; fo) ⟨_,g⟩
  have a : Record M X e j d := by
    refine ⟨he,?_⟩
    intro i hi ne
    unfold digit
    rw [m.row h f hj he,m.row h f hj hi,ite_eq_left rfl,ite_eq_right ne]
    exact ⟨fun u hu => Classical.byContradiction (min u hu),nd⟩
  refine ⟨d,(total _ _).resolve_right (fun q => m.flat h f hj hj _ q (record_diff a)),?_,a⟩
  apply (split_lt _ _).resolve_right
  intro l
  exact t _ (next _) (fun u hu => record_flat a u (tll hu l)) _ (record_diff a)

end Trio
end IU641.FO
