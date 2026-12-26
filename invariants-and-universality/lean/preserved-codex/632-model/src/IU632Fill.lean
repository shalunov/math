import IU632Pattern
import IU632NoEnumeration

/-! The first three holes are canonical. Internal induction gives a supply
of distinct quotient entries, which can be permuted to prescribe a triple. -/
open IU16410 IU823FO IU823FO.TraceP Classical
noncomputable section
namespace InvariantsUniversality.Chapter6.InternalJ
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 800000
set_option maxRecDepth 3000

def FirstThree (n : N M) (κ t i j k : M.obj) :=
  Hole n κ t i ∧ Hole n κ t j ∧ Hole n κ t k ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
  (∀ a, Hole n κ t a → ¬ M.mem a i) ∧
  (∀ a, Hole n κ t a → a ≠ i → ¬ M.mem a j) ∧
  (∀ a, Hole n κ t a → a ≠ i → a ≠ j → ¬ M.mem a k)

def ReadsThree (n : N M) (κ t u T : M.obj) :=
  ∃ i j k, FirstThree n κ t i j k ∧ ∃ x y z,
    read M u i = leftTag M x ∧ read M u j = leftTag M y ∧ read M u k = leftTag M z ∧
    ∀ a, M.mem a T ↔ a = x ∨ a = y ∨ a = z

variable {n : N M} {κ t i j k A T : M.obj}

theorem first_three (h : ThreeHoles n κ t) : ∃ i j k, FirstThree n κ t i j k := by
  obtain ⟨x,y,z,hx,hy,hz,xy,xz,yz⟩ := h
  obtain ⟨B,hB⟩ := sep (M:=M) n.v (p:=fun a => read M t a = κ) (by fo)
  have ex (a) : M.mem a B ↔ Hole n κ t a := hB a
  obtain ⟨i,hi,mi⟩ := M.foundation B (fun e => M.empty_spec _ (e ▸ (ex _).mpr hx))
  obtain ⟨C,hC⟩ := sep (M:=M) B (p:=fun a => a ≠ i) (by fo)
  have pair : ∃ a b, M.mem a C ∧ M.mem b C ∧ a ≠ b := by
    have c (a) (ha : Hole n κ t a) (ne : a ≠ i) : M.mem a C :=
      (hC _).mpr ⟨(ex _).mpr ha,ne⟩
    by_cases u : x = i
    · exact ⟨y,z,c _ hy (u ▸ xy.symm),c _ hz (u ▸ xz.symm),yz⟩
    by_cases v : y = i
    · exact ⟨x,z,c _ hx u,c _ hz (v ▸ yz.symm),xz⟩
    exact ⟨x,y,c _ hx u,c _ hy v,xy⟩
  obtain ⟨a,b,ha,hb,ab⟩ := pair
  obtain ⟨j,hj,mj⟩ := M.foundation C (fun e => M.empty_spec _ (e ▸ ha))
  obtain ⟨D,hD⟩ := sep (M:=M) C (p:=fun r => r ≠ j) (by fo)
  have ne : D ≠ M.empty := by
    intro e
    by_cases u : a = j
    · exact M.empty_spec _ (e ▸ (hD _).mpr ⟨hb,u ▸ ab.symm⟩)
    exact M.empty_spec _ (e ▸ (hD _).mpr ⟨ha,u⟩)
  obtain ⟨k,hk,mk⟩ := M.foundation D ne
  obtain ⟨hjb,ji⟩ := (hC _).mp hj
  obtain ⟨hkc,kj⟩ := (hD _).mp hk
  obtain ⟨hkb,ki⟩ := (hC _).mp hkc
  exact ⟨i,j,k,(ex _).mp hi,(ex _).mp hjb,(ex _).mp hkb,ji.symm,ki.symm,kj.symm,
    fun r hr e => mi r e ((ex _).mpr hr),
    fun r hr u e => mj r e ((hC _).mpr ⟨(ex _).mpr hr,u⟩),
    fun r hr u v e => mk r e ((hD _).mpr ⟨(hC _).mpr ⟨(ex _).mpr hr,u⟩,v⟩)⟩

theorem first_unique {i' j' k' : M.obj} (h : FirstThree n κ t i j k)
    (h' : FirstThree n κ t i' j' k') : i = i' ∧ j = j' ∧ k = k' := by
  have eq (a b) (ha : Hole n κ t a) (hb : Hole n κ t b)
      (u : ¬ M.mem a b) (v : ¬ M.mem b a) : a = b :=
    ((nat_ordinal n).2.2 a b ha.1 hb.1).resolve_right (fun e => e.elim u v)
  obtain ⟨hi,hj,hk,ij,ik,jk,mi,mj,mk⟩ := h
  obtain ⟨hi',hj',hk',ij',ik',jk',mi',mj',mk'⟩ := h'
  obtain rfl := eq _ _ hi hi' (mi' _ hi) (mi _ hi')
  obtain rfl := eq _ _ hj hj' (mj' _ hj ij.symm) (mj _ hj' ij'.symm)
  exact ⟨rfl,rfl,eq _ _ hk hk' (mk' _ hk ik.symm jk.symm) (mk _ hk' ik'.symm jk'.symm)⟩

private def Supply (n : N M) (A f : M.obj) :=
  (∀ i, M.mem i n.v → M.mem (read M f i) A) ∧
  ∀ i j, M.mem i n.v → M.mem j n.v → read M f i = read M f j → i = j

private theorem supply (n : N M) (ha : full M.mem A (quot M)) :
    ∃ f, Supply n A f := by
  apply D.ind (r:=fun m => ∃ f, Supply m A f) _ _ _ n
  · unfold Supply
    fo
  · exact ⟨M.empty,fun i hi => (M.empty_spec i hi).elim,
      fun i _ hi => (M.empty_spec i hi).elim⟩
  rintro m ⟨f,hf⟩
  have fresh : ∃ x, M.mem x A ∧ ∀ i, M.mem i m.v → read M f i ≠ x := by
    apply Classical.byContradiction
    intro h
    apply no_enumeration (h:=f) ha
    intro x hx
    apply Classical.byContradiction
    intro e
    exact h ⟨x,hx,fun i hi hi' => e ⟨i,nat_sub_omega m i hi,hi'⟩⟩
  obtain ⟨x,hx,ne⟩ := fresh
  let F := fun i => if i = m.v then x else read M f i
  have d : V (base M) F := V.ite ((V.root M).eq (V.const _)) (V.const _) ((V.const _).rd (V.root M))
  obtain ⟨g,hg,w⟩ := graph_exists_on (M:=M) (S m).v (B:=fun _ => True) d (fun _ _ => trivial)
  have old (i) (hi : M.mem i m.v) : read M g i = read M f i := by
    rw [read_spec hg (w i ((mem_succ _ _ _).mpr (.inl hi)))]
    exact ite_eq_right (fun e => mem_irrefl M _ (e ▸ hi))
  have new : read M g m.v = x := by
    rw [read_spec hg (w _ ((mem_succ _ _ _).mpr (.inr rfl)))]
    exact ite_eq_left rfl
  refine ⟨g,?_,?_⟩
  · intro i hi
    rcases (mem_succ M m.v i).mp hi with e|rfl
    · rw [old i e]
      exact hf.1 i e
    · rwa [new]
  intro i j hi hj e
  rcases (mem_succ M m.v i).mp hi with u|rfl <;> rcases (mem_succ M m.v j).mp hj with v|rfl
  · rw [old i u,old j v] at e
    exact hf.2 i j u v e
  · rw [old i u,new] at e
    exact (ne i u e).elim
  · rw [old j v,new] at e
    exact (ne j v e.symm).elim
  · rfl

private theorem prescribe {f x : M.obj} (h : Supply n A f) (hi : M.mem i n.v)
    (hx : M.mem x A) :
    ∃ g, Supply n A g ∧ read M g i = x ∧
      ∀ j, M.mem j n.v → j ≠ i → read M f j ≠ x → read M g j = read M f j := by
  let a := read M f i
  let swap := fun q => if q = a then x else if q = x then a else q
  have l : swap a = x := ite_eq_left rfl
  have r : swap x = a := by
    by_cases e : x = a
    · exact (ite_eq_left e).trans e
    exact (ite_eq_right e).trans (ite_eq_left rfl)
  have fixed (z) (u : z ≠ a) (v : z ≠ x) : swap z = z :=
    (ite_eq_right u).trans (ite_eq_right v)
  have inv (z) : swap (swap z) = z := by
    by_cases u : z = a
    · rw [u,l,r]
    by_cases v : z = x
    · rw [v,r,l]
    rw [fixed z u v,fixed z u v]
  have d : V (base M) (fun j => swap (read M f j)) := by
    have w := (V.const f).rd (V.root M)
    exact V.ite (w.eq (V.const _)) (V.const _) (V.ite (w.eq (V.const _)) (V.const _) w)
  obtain ⟨g,hg,w⟩ := graph_exists_on (M:=M) n.v (B:=fun _ => True) d (fun _ _ => trivial)
  have e (j) (hj : M.mem j n.v) : read M g j = swap (read M f j) := read_spec hg (w _ hj)
  refine ⟨g,⟨?_,?_⟩,(e _ hi).trans l,fun j hj u v =>
    (e _ hj).trans (fixed _ (fun k => u (h.2 _ _ hj hi k)) v)⟩
  · intro j hj
    rw [e _ hj]
    by_cases u : read M f j = a
    · rwa [u,l]
    by_cases v : read M f j = x
    · rw [v,r]
      exact h.1 i hi
    rw [fixed _ u v]
    exact h.1 j hj
  intro j k hj hk eq
  rw [e _ hj,e _ hk] at eq
  exact h.2 _ _ hj hk ((inv _).symm.trans ((congrArg swap eq).trans (inv _)))

private theorem realize_supply {f : M.obj} (p : Pattern n κ t) (h : Supply n A f) :
    ∃ u, Respects n κ A t u ∧
      ∀ i, Hole n κ t i → read M u i = leftTag M (read M f i) := by
  let F := fun i => if read M t i = κ then leftTag M (read M f i) else rightTag M (read M t i)
  have d : V (base M) F := by
    have w := (V.const t).rd (V.root M)
    exact V.ite (w.eq (V.const _)) ((V.const _).ord ((V.const _).rd (V.root M))) ((V.const _).ord w)
  have typed (i) (hi : M.mem i n.v) : M.mem (F i) (tagged M A κ) := by
    apply (mem_tagged _ _ _ _).mpr
    by_cases e : read M t i = κ
    · exact .inl ⟨_,h.1 _ hi,ite_eq_left e⟩
    exact .inr ⟨_,p.ord hi e,ite_eq_right e⟩
  obtain ⟨u,hu,w⟩ := graph_exists_on (M:=M) n.v (B:=fun y => M.mem y (tagged M A κ)) d typed
  have e (i) (hi : M.mem i n.v) : read M u i = F i := read_spec hu (w _ hi)
  have fill : Fills n κ t u := by
    intro i hi
    rw [e _ hi]
    unfold F
    by_cases a : read M t i = κ
    · rwa [ite_eq_left a,rowValue_left]
    rw [ite_eq_right a,rowValue_right (p.ord hi a)]
  have left (i) (hi : Hole n κ t i) : read M u i = leftTag M (read M f i) :=
    (e _ hi.1).trans (ite_eq_left hi.2)
  refine ⟨u,⟨⟨hu,?_⟩,fill⟩,left⟩
  intro i j hi hj eq
  have same : read M t i = read M t j := by rw [fill i hi,fill j hj,eq]
  by_cases a : read M t i = κ
  · rw [left i ⟨hi,a⟩,left j ⟨hj,same.symm.trans a⟩] at eq
    exact h.2 _ _ hi hj (op_inj (M:=M) eq).2
  exact p.2 _ _ hi hj a same

theorem realize_any (p : Pattern n κ t) (ha : full M.mem A (quot M)) :
    ∃ u, Respects n κ A t u := by
  obtain ⟨_,h⟩ := supply n ha
  obtain ⟨u,r,_⟩ := realize_supply p h
  exact ⟨u,r⟩

theorem realize_three (p : Pattern n κ t) (w : ThreeHoles n κ t)
    (ha : full M.mem A (quot M)) (hT : triple M.mem A T) :
    ∃ u, Respects n κ A t u ∧ ReadsThree n κ t u T := by
  obtain ⟨i,j,k,h⟩ := first_three w
  obtain ⟨hi,hj,hk,ij,ik,jk,minima⟩ := h
  obtain ⟨subT,x,y,z,xy,xz,yz,mem⟩ := hT
  have hx := subT x ((mem x).mpr (.inl rfl))
  have hy := subT y ((mem y).mpr (.inr (.inl rfl)))
  have hz := subT z ((mem z).mpr (.inr (.inr rfl)))
  obtain ⟨_,a⟩ := supply n ha
  obtain ⟨_,b,bx,_⟩ := prescribe a hi.1 hx
  obtain ⟨_,c,cy,keep⟩ := prescribe b hj.1 hy
  have cx := (keep i hi.1 ij (fun e => xy (bx.symm.trans e))).trans bx
  obtain ⟨_,d,dz,fix⟩ := prescribe c hk.1 hz
  have dx := (fix i hi.1 ik (fun e => xz (cx.symm.trans e))).trans cx
  have dy := (fix j hj.1 jk (fun e => yz (cy.symm.trans e))).trans cy
  obtain ⟨u,r,e⟩ := realize_supply p d
  refine ⟨u,r,i,j,k,?_,x,y,z,?_,?_,?_,mem⟩
  · exact ⟨hi,hj,hk,ij,ik,jk,minima⟩
  · rw [e i hi,dx]
  · rw [e j hj,dy]
  · rw [e k hk,dz]

end InvariantsUniversality.Chapter6.InternalJ
