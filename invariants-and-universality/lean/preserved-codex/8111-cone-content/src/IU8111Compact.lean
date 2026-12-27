import IU8111Content

/-! Internal compactness and extensionality of the fair open cost.
In particular no choice of an enumeration affects the cut. -/
open IU16410 IU823FO IU821FO
noncomputable section
namespace IU8111
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 4500
variable {Γ : Type u} {A : Ctx M Γ}
variable {i j k : Γ → N M} {x y : Γ → Real M} {t v : Γ → Fn M}

variable {U V : Real M} {m n : N M}

/-- A cylinder on which no stage of V yet covers the specified clopen. -/
def GapAt (U V : Real M) (m i w : N M) :=
  ∀ n, ∃ a, Cyl a i = w ∧ stage U 0 m a ∧ ¬stage V 0 n a

theorem gapD (U V : Real M) (m : N M) (a : Num A i) (b : Num A j) :
    D A (fun z => GapAt U V m (i z) (j z)) := by
  apply D.allN; apply D.exR
  let r := RV.view (IU823FO.V.last A.up)
  let u := (Num.norm (IU823FO.V.last A)).up
  exact ((cylD r a.up.up).eq b.up.up).and (((stageR U 0 m) r).and
    (stageD (RV.const V) (Num.const 0) u r).neg)

def nextBit (U V : Real M) (m i w : N M) :=
  if GapAt U V m (S i) (extend w 0) then 0 else (1 : N M)
def advance (U V : Real M) (m i w : N M) := extend w (nextBit U V m i w)

theorem nextD (U V : Real M) (m : N M) (a : Num A i) (b : Num A j) :
    Num A (fun z => nextBit U V m (i z) (j z)) :=
  Num.cond (gapD U V m a.s (b.lo.s.cp ((Num.const 0).cp b.hi))) (Num.const _) (Num.const _)

theorem advanceStep (U V : Real M) (m : N M) : Step (advance U V m) :=
  fun a b => b.lo.s.cp ((nextD U V m a b).cp b.hi)

theorem propagate {i w : N M} (h : GapAt U V m i w) :
    GapAt U V m (S i) (advance U V m i w) := by
  unfold advance nextBit
  split
  · assumption
  rename_i e
  obtain ⟨j,hj⟩ := Classical.not_forall.mp e
  intro n
  obtain ⟨a,q,v,r⟩ := h (plus j n)
  have u : ¬stage V 0 j a := fun g => r (stage_mono (leP _ _) _ g)
  have p : ¬stage V 0 n a := fun g => r (stage_mono (leQ _ _) _ g)
  have b : bit a i = 0 ∨ bit a i = 1 := by unfold bit; split <;> simp
  rcases b with b|b
  · exact (hj ⟨a,by rw [cyl_extend,q,b],v,u⟩).elim
  exact ⟨a,by rw [cyl_extend,q,b],v,p⟩

theorem finite_cover (u : ∀ a, stage U 0 m a → OpenAt V 0 a) :
    ∃ n, ∀ a, stage U 0 m a → stage V 0 n a := by
  apply Classical.byContradiction
  intro e
  let w := iter (cp 0 0) (advance U V m)
  have sd := @advanceStep _ U V m
  have d : Inside w := graph_exists (Num.iter (s:=fun _ => advance U V m) (Num.const _)
    (Num.norm (IU823FO.V.root M)) (sd (Num.norm (IU823FO.V.last (base M))).up (Num.norm (IU823FO.V.last _))))
  have g (i : N M) : GapAt U V m i (w i) := by
    apply D.ind (r:=fun j => GapAt U V m j (w j)) _ _ _ i
    · let l := Num.norm (IU823FO.V.root M)
      exact gapD U V m l ((FnV.fixed d).call l)
    · intro n
      apply Classical.byContradiction
      intro v
      apply e
      refine ⟨n,fun a t => not_not.mp fun r => v ⟨a,?_,t,r⟩⟩
      exact ((level_zero _).mp ⟨a,rfl⟩).trans (iter_zero _ sd).symm
    · intro j h
      rw [show w (S j) = advance U V m j (w j) from iter_succ _ sd _]
      exact propagate h
  let t := fun i => nextBit U V m i (w i)
  have ht : Inside t := graph_exists (nextD U V m (Num.norm (IU823FO.V.root M))
    ((FnV.fixed d).call (Num.norm (IU823FO.V.root M))))
  let r := tape t
  have eq (i : N M) : Cyl r i = w i := by
    apply D.ind (r:=fun j => Cyl r j = w j) _ _ _ i
    · let l := Num.norm (IU823FO.V.root M)
      exact (cylD (RV.const r) l).eq ((FnV.fixed d).call l)
    · exact ((level_zero _).mp ⟨r,rfl⟩).trans (iter_zero _ sd).symm
    · intro j q
      change Cyl (tape t) (S j) = _
      rw [cyl_extend,ht.bit_tape,show w (S j) = advance U V m j (w j) from iter_succ _ sd _]
      change extend (Cyl r j) (bool (t j)) = extend (w j) (t j)
      rw [q]
      unfold t nextBit; split <;> simp
  obtain ⟨a,pa,ha,_⟩ := g m 0
  have m1 : Agree a r m := agreeCyl (by rw [pa,← eq]; exact own _ _)
  obtain ⟨n,l⟩ := (covered V r 0).mp (u r (stageL U 0 m a r m1 ha))
  obtain ⟨b,pb,_,hb⟩ := g n n
  have m2 : Agree r b n := agreeCyl (by rw [eq,← pb]; exact own _ _)
  exact hb (stageL V 0 n r b m2 l)

theorem cap_mono {k a : N M} (sub : ∀ x, OpenAt U 0 x → OpenAt V 0 x)
    (cap : Cap V k a) : Cap U k a := by
  intro m
  obtain ⟨n,d⟩ := finite_cover (U:=U) (V:=V) (m:=m) (fun x p => sub x (stage_open x p))
  have s := size_mono (stageR U 0 m) (stageR V 0 (plus m n)) (plus m n)
    (fun x p => stage_mono (leQ m n) x (d x p))
  rw [size_scale (stageR _ _ _) (stageL _ _ _)] at s
  have v := ll (stretch_mono k s) (cap (plus m n))
  rw [stretch_swap,stretch_assoc] at v
  exact cancel_stretch v

end IU8111
