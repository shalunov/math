import CheckSeminorm1796

/-! Index every candidate by the donor's power enumeration. At the
chosen exponent a bad candidate is replaced by a named zero row. -/
noncomputable section
namespace IU1796.Selector
open Cardinal Filter EastonBV EastonBV.Name IU1631 IU1632 IU1794 IU1794.Extension
open FixedCardinal FixedCardinal.SectionHost IU1796.Groups
universe u
variable {M : Hull.{u}} {G : Generic M C.{u}} {h : Closed M}

def slotAt : Vec.{u} × ULift.{u} ℚ ↪ Label.{u} := by
  apply Classical.choice
  apply (Cardinal.le_def _ _).mp
  rw [mk_prod,lift_id,lift_id,mk_ord_toType,vec_size]
  exact mul_le_of_le fixedK_uncountable.le le_rfl (mk_le_aleph0.trans fixedK_uncountable.le)

def store (a : Row.{u}) : W.{u} :=
  Power.bits (κ := K) (Function.extend slotAt (fun v => a v.1 v.2.down) (fun _ => ⊥))

def decode (w : W.{u}) : Row.{u} :=
  fun x q => mem (checked C (slotAt (x,⟨q⟩))) w

theorem read_store (a : Row.{u}) : decode (store a) = a := by
  funext x q
  rw [decode,store,Power.mem_bits,slotAt.injective.extend_apply]

theorem agree {x y : W.{u}} (s : Same G x y) (v : Vec.{u}) (q : ℚ) :
    G.holds (decode x v q) ↔ G.holds (decode y v q) :=
  ⟨fun t => In.move t (reflexive _ _) s,fun t => In.move t (reflexive _ _) s.symm⟩

theorem code_same {x y : W.{u}} {p : ℝ} (s : Same G x y) (c : Code h G p (decode x)) :
    Code h G p (decode y) := by
  obtain ⟨f,hf,k⟩ := c
  exact ⟨f,hf,fun v q => (agree s _ _).symm.trans (k v q)⟩

def emptyRow : Row.{u} := fun _ => constCut 0

theorem empty_code {p : ℝ} (hp : 2 < p) (t : Arithmetic G) : Code h G p emptyRow := by
  have z := (t.rat 0).2
  rw [norm_zero] at z
  refine ⟨0,fun x y => ?_,fun _ => z⟩
  simp only [zero_apply,Real.zero_rpow (show p ≠ 0 by linarith)]
  norm_num

def chooseAt (e : Cut.{u}) (w : W.{u}) :=
  branch (accepted (decode w) e) w (store emptyRow)

def listName (e : Cut.{u}) (r : Places.{u} → W.{u}) :=
  IU1631.graph (fun i => chooseAt e (r i))

def SelectedRows (h : Closed M) (G : Generic M C.{u}) (p : ℝ) (L : W.{u}) :=
  Own M L ∧ IU1794.Extension.Reads G Places.{u} L ∧
  (∀ i : Places.{u}, Has M i → In G (Raw.read L i) (Power.name C K) ∧
    Has M (decode (Raw.read L i)) ∧ Code h G p (decode (Raw.read L i))) ∧
  ∀ a : Row.{u}, Has M a → Code h G p a → ∃ i : Places.{u}, Has M i ∧
    Same G (store a) (Raw.read L i)

theorem stores (G : Generic M C.{u}) (a : Row.{u}) :
    In G (store a) (Power.name C K) := by
  rw [In,store,Power.mem_name,Power.bits_sub]
  exact G.top

theorem selected :
    ∀ᶠ M in club, ∀ G : Generic M C.{u}, ∀ h : Closed M, Conclusion G K fixedTheta →
      ∀ p, RealIn G p → 2 < p → ∃ L, SelectedRows h G p L := by
  have ng (e : Cut.{u}) (x : W.{u}) := (Truth.atom (accepted (decode x) e)).neg
  unfold Truth at ng
  have ownlist (e : Cut.{u}) (r : Places.{u} → W.{u}) := (own (listName e r)).and
    ((truth_reads _ (listName e r)).yes (Raw.family_graph (fun i => chooseAt e (r i))).1)
  filter_upwards [accepted_iff.{u},arithmetic.{u},diagonalS fun a : IU1796.Table C.{u} => has (a 0),
    diagonalS fun a => own (store.{u} a),diagonal fun w => has (decode.{u} w),
    diagonalS fun e => (diagonal (ng e)).and (diagonal (ownlist e)),
    diagonal fun r : Places.{u} → W.{u} => diagonalS fun i => own (r i),
    diagonal fun L : W.{u} => diagonalS fun i : Places.{u} => own (Raw.read L i)]
    with M ok t exp st rd n rv lv G h c p hp h2
  obtain ⟨a,ha,f⟩ := hp
  let e := a 0
  have he : At G e p := ⟨exp _ ha,f 0⟩
  obtain ⟨r,hr,all,_,cov⟩ := c.power.enumeration
  obtain ⟨ne,b⟩ := n e he.1
  obtain ⟨hl,read⟩ := b r hr
  let L := listName e r
  have ev (i : Places.{u}) : Same G (Raw.read L i) (chooseAt e (r i)) :=
    G.mono (graph_read (fun j => chooseAt e (r j)) i).ge G.top
  have good (i : Places.{u}) (hi : Has M i) :=
    ok G h (decode (r i)) (rd _ (rv _ hr _ hi)) e p he (by linarith : 0 < p)
  have use (i : Places.{u}) (g : G.holds (accepted (decode (r i)) e)) :
      Same G (Raw.read L i) (r i) :=
    (ev i).trans (G.mono (sides _ _ _).1 g)
  refine ⟨L,hl,read G,?_,?_⟩
  · intro i hi
    have o := rd _ (lv L hl i hi)
    by_cases g : G.holds (accepted (decode (r i)) e)
    · have s := (use i g).symm
      exact ⟨(all i hi).move s (reflexive _ _),o,code_same s ((good i hi).mp g)⟩
    · have s : Same G (store emptyRow) (Raw.read L i) :=
        Same.symm ((ev i).trans (G.mono (sides _ _ _).2 ((ne _ (rv _ hr i hi) G).mpr g)))
      refine ⟨(stores G _).move s (reflexive _ _),o,code_same s ?_⟩
      rw [read_store]
      exact empty_code h2 (t G)
  · intro z hz goodz
    obtain ⟨i,hi,s⟩ := cov _ (st _ hz) (stores G z)
    have a' : Code h G p (decode (store z)) := by rwa [read_store]
    exact ⟨i,hi,s.trans (use _ ((good i hi).mpr (code_same s a'))).symm⟩

end IU1796.Selector
