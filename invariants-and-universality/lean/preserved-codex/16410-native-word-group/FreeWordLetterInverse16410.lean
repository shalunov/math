import FreeWordAssoc16410

/-! Genuine signed singleton words and their opposite-word inverses on
the actual normalized product graph. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6500000

namespace IU16410.FreeWord
open ZFCModel SINMetric
variable {M : ZFCModel.{0}}

def InversePair (M : ZFCModel.{0}) (op e x y : M.obj) : Prop :=
  M.app op (M.ordered x y) = e ∧ M.app op (M.ordered y x) = e

theorem table_value_mem {A W opp D op x y : M.obj} (T : ProductTable M A W opp D op)
    (hx : M.mem x W) (hy : M.mem y W) : M.mem (M.app op (M.ordered x y)) W :=
  (T.map.2 _ ((T.domain _).mpr ⟨x,y,hx,hy,rfl⟩)).1

private theorem one_nat (M : ZFCModel.{0}) : M.mem M.one M.omega :=
  M.laws.infinity.1.2 _ M.laws.infinity.1.1

private theorem zero_one (M : ZFCModel.{0}) : M.mem M.empty M.one :=
  (M.mem_succ _ _).mpr (.inr rfl)

theorem singleton_reduced {A opp l : M.obj} (L : M.Map l M.one A) : Reduced M opp l := by
  intro i j x y eq ix jy _
  have j0 : j = M.empty := ((M.mem_succ _ _).mp (pair_domain L jy).1).elim
    (fun bad => (M.laws.empty_spec _ bad).elim) id
  exact M.succ_ne _ (eq.symm.trans j0)

theorem singleton_word {A opp a : M.obj} (ha : M.mem a A) :
    ∃ f, M.Map f M.one A ∧ M.atPair f M.empty a ∧
      Code M A M.omega opp (M.ordered M.one f) := by
  obtain ⟨f,F,_,last⟩ := append_map (empty_map A) ha
  exact ⟨f,F,last,(code_read (M := M)).mpr ⟨one_nat M,F,singleton_reduced F⟩⟩

theorem empty_step_singleton {opp a f : M.obj} (last : M.atPair f M.empty a) :
    Step M opp (M.ordered M.empty M.empty) a (M.ordered M.one f) :=
  step_read.mpr (.inr ⟨rfl,fun i y h => (M.laws.empty_spec (M.ordered i y) h).elim,
    last,fun ⟨i,_,eq,_,_⟩ => M.succ_ne i eq.symm⟩)

theorem product_single_step {A W opp D op x a l : M.obj}
    (char : ∀ z, M.mem z W ↔ Code M A M.omega opp z)
    (T : ProductTable M A W opp D op) (hx : M.mem x W)
    (L : M.Map l M.one A) (last : M.atPair l M.empty a) :
    Step M opp x a (M.app op (M.ordered x (M.ordered M.one l))) := by
  have cod : Code M A M.omega opp (M.ordered M.one l) :=
    code_read.mpr ⟨one_nat M,L,singleton_reduced L⟩
  obtain ⟨p,P,_⟩ := finite_run_from_stack char ((char _).mp hx) L (one_nat M)
  have ev := T.eval x (M.ordered M.one l) M.one l p hx ((char _).mpr cod) rfl (one_nat M) L P
  have s := P.step M.empty (zero_one M)
  change Step M opp (M.app p M.empty) (M.app l M.empty) (M.app p M.one) at s
  rw [P.start_eq,map_at L last,← ev] at s
  exact s

/-- The product of a literal singleton letter and its signed opposite
is the original empty word, in both orders. -/
theorem singleton_inverse_pair {A S W opp D op a f g : M.obj}
    (I : Signed M A S opp) (char : ∀ z, M.mem z W ↔ Code M S M.omega opp z)
    (T : ProductTable M S W opp D op) (ha : M.mem a S)
    (F : M.Map f M.one S) (G : M.Map g M.one S)
    (fa : M.atPair f M.empty a) (ga : M.atPair g M.empty (M.app opp a)) :
    InversePair M op (M.ordered M.empty M.empty) (M.ordered M.one f) (M.ordered M.one g) := by
  have cf : Code M S M.omega opp (M.ordered M.one f) :=
    code_read.mpr ⟨one_nat M,F,singleton_reduced F⟩
  have cg : Code M S M.omega opp (M.ordered M.one g) :=
    code_read.mpr ⟨one_nat M,G,singleton_reduced G⟩
  have mf := (char _).mpr cf
  have mg := (char _).mpr cg
  have undoF := product_single_step char T mf G ga
  have undoG := product_single_step char T mg F fa
  exact ⟨step_opposite I ha (empty_code S opp) cf ((char _).mp (table_value_mem T mf mg))
     (empty_step_singleton fa) undoF,
    step_opposite I (I.map.2 _ ha).1 (empty_code S opp) cg ((char _).mp (table_value_mem T mg mf))
     (empty_step_singleton ga) ((I.involutive _ ha).symm ▸ undoG)⟩

end IU16410.FreeWord
