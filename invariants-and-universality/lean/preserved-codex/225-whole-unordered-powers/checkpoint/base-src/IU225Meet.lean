import IU225Transport
open IU16410 IU823FO Classical
noncomputable section
namespace IU225.Necessity
open IU225.Avoid IU225.Shuffle IU823FO.Machine
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
variable {A B : ListCode M} {a b c d E F H Z : M.obj} {q x y z i j : N M}

theorem changeWidth {l : M.obj} {n k t : N M} (h : k ≤ i)
    (u : ∀ j, j < n → val M l j ≤ i) (v : cost a l i n ≤ powTwo (cut i k))
    (e : i ≤ t) : cost a l t n ≤ powTwo (cut t k) := by
  apply D.ind (r:=fun t => i ≤ t → cost a l t n ≤ powTwo (cut t k)) _ _ _ t e
  · unfold cost Has powTwo; fx
  · intro w; rw [← anti w (zle _)]; exact v
  intro t ih lte
  rcases lte with rfl|w
  · exact v
  have p := ltS.mp w
  rw [scale _ _ (fun j hj => ll (u j hj) p),liftCut (ll h p),powerS]
  exact tmon (ih p)

def Merge (M : Model.{u}) (a b c d s l : M.obj) :=
  ∀ i, (Has s (ev i) ↔ Has a i) ∧ (Has s (S (ev i)) ↔ Has c i) ∧
    val M l (ev i) = val M b i ∧ val M l (S (ev i)) = val M d i

variable {s l : M.obj}
theorem mergeCost (m : Merge M a b c d s l) (w n : N M) :
    cost s l w (ev n) = plus (cost a b w n) (cost c d w n) := by
  apply D.ind (r:=fun n => cost s l w (ev n) =
    plus (cost a b w n) (cost c d w n)) _ _ _ n
  · unfold cost Has powTwo ev; fx
  · rw [ev0,costZ,costZ,costZ,zp]
  intro i ih
  obtain ⟨p,q,u,v⟩ := m i
  rw [evS,costS,costS s,costS a,costS c,ih,u,v]
  by_cases h : Has a i <;> by_cases f : Has c i <;>
    simp only [p,q,h,f,ite_true,ite_false,IU863.assoc]
  all_goals first | (rw [comm (cost c d w i)]; done) |
    rw [← IU863.assoc (cost c d w i),comm (cost c d w i),IU863.assoc]

theorem mergeBudget (m : Merge M a b c d s l) {k : N M}
    (p : Budget a b (S k)) (r : Budget c d (S k)) : Budget s l k := by
  intro n
  obtain ⟨t,h,u,v⟩ := p n
  obtain ⟨w,g,e,j,z⟩ := largeBudget r n t
  refine ⟨w,.inr (Sle.mp g),?_,?_⟩
  · intro i lti
    rcases parity i with ⟨y,rfl|rfl⟩
    · rw [(m y).2.2.1]
      exact ll (u _ (llt (leP y y) lti)) e
    · rw [(m y).2.2.2]
      exact j _ (llt (leP y y) (trans (IU823FO.next _) lti))
  apply ll (prefixCost s l w (show n ≤ ev n from leP n n))
  rw [mergeCost m]
  exact ll (monot (changeWidth h u v e) z) (.inl (pay (Sle.mp g)))

def mix (a c : M.obj) (i : N M) :=
  (hi (div2 i) = 0 ∧ Has a (lo (div2 i))) ∨
  (hi (div2 i) ≠ 0 ∧ Has c (lo (div2 i)))
theorem mix0 (a c : M.obj) (i : N M) : mix a c (ev i) ↔ Has a i := by
  simp [mix,div_even]
theorem mix1 (a c : M.obj) (i : N M) : mix a c (S (ev i)) ↔ Has c i := by
  simp [mix,div_odd,nz]

theorem meet {P Q : Real M → Prop} (p : Full P) (u : Full Q) :
    Full (fun r => P r ∧ Q r) := by
  intro k
  obtain ⟨a,b,t,g,v⟩ := p (S k)
  obtain ⟨c,d,w,h,f⟩ := u (S k)
  let s := collect M (mix a c)
  have sc (i) : Has s i ↔ mix a c i :=
    collect_spec (P:=mix a c) (by unfold mix div2 toggle Has; fx) _
  obtain ⟨l,e⟩ := code (M:=M) (f:=fun i => if hi (div2 i) = 0 then
    val M b (lo (div2 i)) else val M d (lo (div2 i))) (by unfold div2 toggle; fx)
  have m : Merge M a b c d s l := fun i =>
    ⟨(sc _).trans (mix0 _ _ i),(sc _).trans (mix1 _ _ i),
      by simp only [e,div_even,hi_cp,lo_cp,ite_true],
      by simp only [e,div_odd,hi_cp,lo_cp,ite_eq_right nz]⟩
  let bits := fun i =>
    (hi (div2 (lo i)) = 0 ∧ Has t (cp (lo (div2 (lo i))) (hi i))) ∨
    (hi (div2 (lo i)) ≠ 0 ∧ Has w (cp (lo (div2 (lo i))) (hi i)))
  have bs := collect_spec (M:=M) (P:=bits) (by unfold bits div2 toggle Has; fx)
  refine ⟨s,l,collect M bits,mergeBudget m g h,fun r bad => ?_⟩
  by_cases hr : P r
  · obtain ⟨i,hi,eq⟩ := f r (fun hq => bad ⟨hr,hq⟩)
    refine ⟨_,(m i).2.1.mpr hi,fun j hj => ?_⟩
    rw [(m i).2.2.2] at hj
    rw [eq _ hj,bs]; simp [bits,div_odd,nz]
  obtain ⟨i,hi,eq⟩ := v r hr
  refine ⟨_,(m i).1.mpr hi,fun j hj => ?_⟩
  rw [(m i).2.2.1] at hj
  rw [eq _ hj,bs]; simp [bits,div_even]

theorem inhabit {P : Real M → Prop} (p : Full P) : ∃ r, P r := by
  obtain ⟨r,h,_⟩ := lowerEscape p 0 (view M M.empty)
  exact ⟨r,h⟩

theorem always (M : Model.{u}) : Full (fun _ : Real M => True) := by
  intro k
  obtain ⟨l,e⟩ := code (M:=M) (f:=fun _ => 0) (by fd)
  refine ⟨M.empty,l,M.empty,fun n => ⟨k,refl _,fun i _ => by rw [e]; exact zle _,?_⟩,
    fun _ h => (h trivial).elim⟩
  have a (n : N M) : cost M.empty l k n = 0 := by
    apply D.ind (r:=fun n => cost M.empty l k n = 0) _ (costZ _ _ _) _ n
    · unfold cost powTwo Has; fx
    intro i ih; rw [costS,ite_eq_right (show ¬ Has M.empty i from M.empty_spec _),ih]
  rw [a]; exact zle _

end IU225.Necessity
