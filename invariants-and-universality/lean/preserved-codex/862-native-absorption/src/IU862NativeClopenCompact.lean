import IU862NativeClopenContent

/-! Compactness for arbitrary model-coded countable open covers, proved
by one deterministic internal binary branch, without an external countable
choice or a standard-naturals assumption. -/
open IU16410 IU823FO IU882 Classical
noncomputable section
namespace IU862.Native.Iteration.Raw
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 4600000
set_option maxRecDepth 6000

def TapeOpen (M : Model.{u}) (P : Real M → Prop) :=
  ∀ x, P x → ∃ n : N M, ∀ y, TapePrefix M n x y → P y

def GoodCoverNode (M : Model.{u}) (E G : M.obj) (w : N M) :=
  ∀ k : N M, ∃ x : Real M, M.mem x.v E ∧ IU821FO.InCyl x w ∧
    ∀ i : N M, i < k → ¬ M.mem x.v (read M G i.v)

variable {Γ : Type u} {A : Ctx M Γ}

theorem dGoodCover (E G : M.obj) {w : Γ → N M} (dw : Num A w) :
    D A (fun t => GoodCoverNode M E G (w t)) := by
  apply D.allN
  apply D.exR
  let x := RV.view (V.last A.up)
  let k := (Num.norm (V.last A)).up
  apply D.and (x.v.mem (V.const E))
  apply D.and (IU821FO.inCylD x dw.up.up)
  apply D.allN
  let i := Num.norm (V.last A.up.up)
  exact (i.lt k.up).imp (x.up.v.mem ((V.const G).rd i.v)).neg

theorem cylinder_matches_label {n w : N M} {x : Real M} (d : IU821FO.Level n w)
    (h : IU821FO.InCyl x w) : IU821FO.Cyl x n = w := by
  obtain ⟨r,rfl⟩ := d
  exact IU821FO.cyl_eq (fun i hi => (IU821FO.agreeCyl h i hi).symm)

theorem extend_pre (w b : N M) : Pre w (IU821FO.extend w b) := by
  constructor
  · exact .inr (by rw [IU821FO.extend,lo_cp]; exact next _)
  · intro i ht
    change look w i = lo (pop (hi (IU821FO.extend w b)) (cut (pred (lo (IU821FO.extend w b))) i))
    rw [IU821FO.extend,lo_cp,hi_cp,pred_s,cutstep ht,pop_shift,hi_cp]
    rfl

theorem good_cover_child {E G : M.obj} {n w : N M} (d : IU821FO.Level n w)
    (good : GoodCoverNode M E G w) :
    GoodCoverNode M E G (IU821FO.extend w 0) ∨ GoodCoverNode M E G (IU821FO.extend w 1) := by
  apply Classical.byContradiction
  intro no
  have a : ¬ GoodCoverNode M E G (IU821FO.extend w 0) := fun h => no (.inl h)
  have b : ¬ GoodCoverNode M E G (IU821FO.extend w 1) := fun h => no (.inr h)
  unfold GoodCoverNode at a b
  rw [not_forall] at a b
  obtain ⟨k,a⟩ := a
  obtain ⟨l,b⟩ := b
  obtain ⟨x,e,c,f⟩ := good (plus k l)
  have q := cylinder_matches_label d c
  have t : IU821FO.InCyl x (IU821FO.extend w (bit x n)) := by
    rw [← q,← IU821FO.cyl_extend]
    exact IU821FO.own x (S n)
  rcases two_bits x n with s|s
  · exact a ⟨x,e,s ▸ t,fun i hi => f i (tll hi (leP k l))⟩
  · exact b ⟨x,e,s ▸ t,fun i hi => f i (tll hi (leQ k l))⟩

def NextCover (M : Model.{u}) (E G : M.obj) (w : N M) :=
  if GoodCoverNode M E G (IU821FO.extend w 0) then IU821FO.extend w 0 else IU821FO.extend w 1

theorem numExtend {w b : Γ → N M} (dw : Num A w) (db : Num A b) :
    Num A (fun t => IU821FO.extend (w t) (b t)) := dw.lo.s.cp (db.cp dw.hi)

theorem numNextCover (E G : M.obj) {w : Γ → N M} (dw : Num A w) :
    Num A (fun t => NextCover M E G (w t)) :=
  Num.cond (dGoodCover E G (numExtend dw (Num.const 0)))
    (numExtend dw (Num.const 0)) (numExtend dw (Num.const 1))

def CoverNode (M : Model.{u}) (E G : M.obj) (n : N M) :=
  iter (cp 0 0) (fun _ w => NextCover M E G w) n

theorem numCoverNode (E G : M.obj) {n : Γ → N M} (dn : Num A n) :
    Num A (fun t => CoverNode M E G (n t)) :=
  Num.iter (s:=fun _ _ w => NextCover M E G w) (Num.const _) dn
    (numNextCover E G (Num.norm (V.last _)))

theorem coverNode_zero (E G : M.obj) : CoverNode M E G 0 = cp 0 0 :=
  iter_zero _ (s:=fun _ w => NextCover M E G w) (fun _ w => numNextCover E G w)

theorem coverNode_succ (E G : M.obj) (n : N M) :
    CoverNode M E G (S n) = NextCover M E G (CoverNode M E G n) :=
  iter_succ _ (s:=fun _ w => NextCover M E G w) (fun _ w => numNextCover E G w) n

theorem coverNode_good {E G : M.obj} (h : GoodCoverNode M E G (cp 0 0))
    (n : N M) : IU821FO.Level n (CoverNode M E G n) ∧ GoodCoverNode M E G (CoverNode M E G n) := by
  apply D.ind (r:=fun n => IU821FO.Level n (CoverNode M E G n) ∧ GoodCoverNode M E G (CoverNode M E G n))
    _ _ _ n
  · let j := Num.norm (V.root M)
    exact (IU821FO.levelD j (numCoverNode E G j)).and (dGoodCover E G (numCoverNode E G j))
  · rw [coverNode_zero]
    exact ⟨IU821FO.level_zero _ |>.mpr rfl,h⟩
  · rintro j ⟨d,e⟩
    rw [coverNode_succ,NextCover]
    split
    · exact ⟨IU821FO.child d (.inl rfl),‹_›⟩
    · exact ⟨IU821FO.child d (.inr rfl),(good_cover_child d e).resolve_left ‹_›⟩

theorem level_length {n w : N M} (d : IU821FO.Level n w) : lo w = n := by
  obtain ⟨x,rfl⟩ := d
  simp [IU821FO.Cyl]

theorem coverNode_prefix (E G : M.obj) (m n : N M) (h : m ≤ n) :
    Pre (CoverNode M E G m) (CoverNode M E G n) := by
  apply D.ind (r:=fun n => m ≤ n → Pre (CoverNode M E G m) (CoverNode M E G n)) _ _ _ n h
  · let j := Num.norm (V.root M)
    exact ((Num.const m).le j).imp (D.pre (Num.const _) (numCoverNode E G j))
  · intro q
    rw [anti q (zle _)]
    exact Pre.refl _
  · intro j ih q
    rcases q with e|e
    · rw [e]
      exact Pre.refl _
    · have a := ih (ltS.mp e)
      apply a.trans
      rw [coverNode_succ,NextCover]
      split <;> apply extend_pre

def CoverBranch (M : Model.{u}) (E G : M.obj) :=
  tape (fun i => look (CoverNode M E G (S i)) i)

theorem coverBranch_cylinder {E G : M.obj} (h : GoodCoverNode M E G (cp 0 0))
    (n : N M) : IU821FO.InCyl (CoverBranch M E G) (CoverNode M E G n) := by
  intro i hi
  have e : Inside (fun i => look (CoverNode M E G (S i)) i) :=
    graph_exists ((numCoverNode E G (Num.norm (V.root M)).s).look (Num.norm (V.root M)))
  have ni : i < n := by rwa [level_length (coverNode_good h n).1] at hi
  have pi := coverNode_prefix E G (S i) n (Sle.mpr ni)
  have ll : i < lo (CoverNode M E G (S i)) := by
    rw [level_length (coverNode_good h (S i)).1]
    exact next _
  rw [CoverBranch,e.bit_tape,pi.2 i ll]

theorem compact_countable_open_cover {E G : M.obj}
    (closed : TapeOpen M (fun x => ¬ M.mem x.v E))
    (opens : ∀ i : N M, TapeOpen M (fun x => M.mem x.v (read M G i.v)))
    (cover : ∀ x : Real M, M.mem x.v E → ∃ i : N M, M.mem x.v (read M G i.v)) :
    ∃ k : N M, ∀ x : Real M, M.mem x.v E → ∃ i : N M, i < k ∧ M.mem x.v (read M G i.v) := by
  apply Classical.byContradiction
  intro contra
  have h : GoodCoverNode M E G (cp 0 0) := by
    intro k
    have h' : ¬ ∀ x : Real M, M.mem x.v E →
        ∃ i : N M, i < k ∧ M.mem x.v (read M G i.v) := fun z => contra ⟨k,z⟩
    obtain ⟨x,ne⟩ := not_forall.mp h'
    have e : M.mem x.v E := by
      by_cases h : M.mem x.v E
      · exact h
      · exact False.elim (ne (fun q => False.elim (h q)))
    refine ⟨x,e,?_,fun i l a => ne (fun _ => ⟨i,l,a⟩)⟩
    intro i l
    exact (lt0 i (by simpa only [lo_cp] using l)).elim
  let b := CoverBranch M E G
  have a : M.mem b.v E := by
    apply Classical.byContradiction
    intro bnot
    obtain ⟨j,ej⟩ := closed b bnot
    obtain ⟨x,xe,xc,_⟩ := (coverNode_good h j).2 0
    have e := (coverBranch_cylinder h j).same xc
    rw [level_length (coverNode_good h j).1] at e
    exact ej x e xe
  obtain ⟨i,hit⟩ := cover b a
  obtain ⟨j,openJ⟩ := opens i b hit
  obtain ⟨x,_,xc,avoid⟩ := (coverNode_good h j).2 (S i)
  have e := (coverBranch_cylinder h j).same xc
  rw [level_length (coverNode_good h j).1] at e
  exact avoid i (next _) (openJ x e)

theorem tapeLocal_open {E : M.obj} {n : N M} (h : TapeLocal M E n) :
    TapeOpen M (fun x => M.mem x.v E) :=
  fun x e => ⟨n,fun y q => (h x y q).mp e⟩

theorem tapeLocal_closed {E : M.obj} {n : N M} (h : TapeLocal M E n) :
    TapeOpen M (fun x => ¬ M.mem x.v E) :=
  fun x e => ⟨n,fun y q a => e ((h x y q).mpr a)⟩

end IU862.Native.Iteration.Raw
end
