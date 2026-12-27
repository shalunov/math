import DouchaExecuteSimpleRows16410

/-! Actual pointwise group maps for the singleton prefix gauge; the
base membership of every scan cut is proved by internal induction. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 43000000
set_option maxRecDepth 16000

namespace IU16410.DouchaMixed
open ZFCModel SINMetric DouchaRoster
variable {M : ZFCModel.{0}}

theorem scan_inside_literal_subgroup {B U : GroupCode M}
    {k n r q : M.obj} (I : LiteralInclusion B U k) (hn : M.mem n M.omega)
    (S : WordScan U r n q) (allBase : ∀ i, M.mem i n → M.mem (M.app r i) B.carrier) :
    ∀ j, M.mem j (M.succ n) → M.mem (M.app q j) B.carrier := by
  have id : B.id = U.id := (I.read _ B.unit_mem).symm.trans I.embed.1.2.1
  let dep (j : M.obj) := M.mem j (M.succ n) → ∀ x, M.atPair q j x → M.mem x B.carrier
  have all : ∀ j, M.mem j M.omega → dep j := by
    refine M.induct (push (M.succ n) (push q (M.env B.carrier)))
      (fun e => M.mem (e 0) (e 1) → ∀ x, M.atPair (e 2) (e 0) x → M.mem x (e 3))
      (by sets16410) ?_ ?_
    · change dep M.empty
      exact fun _ _ p => ((id.trans S.start.symm).trans (map_at S.map p)) ▸ B.unit_mem
    · intro i _ ih
      change dep i at ih
      change dep (M.succ i)
      intro sj v rv
      have iN := insertion_predecessor_row hn sj
      have it := (M.mem_succ _ _).mpr (.inl iN)
      have qi := ih it _ (S.map.2 _ it).2
      exact (S.step i iN ▸ (I.mul_mem qi (allBase _ iN))) |> (fun p => (map_at S.map rv) ▸ p)
  exact fun j hj => all j (M.omega_ord.1 _ (M.laws.infinity.1.2 _ hn) _ hj) hj _ (S.map.2 _ hj).2

theorem model_word_multiply (U : GroupCode M) {n a b : M.obj}
    (A : M.Map a n U.carrier) (B : M.Map b n U.carrier) :
    ∃ w, M.Map w n U.carrier ∧ ∀ i, M.mem i n → M.app w i = U.prod (M.app a i) (M.app b i) := by
  let env := push a (push b (M.env U.mul))
  obtain ⟨w,W⟩ := M.relate n U.carrier env (fun e => ∃ x y, M.atPair (e 2) (e 0) x ∧
      M.atPair (e 3) (e 0) y ∧ MulValues M (e 4) x y (e 1))
    ((D.atPair M 7 2 1).both ((D.atPair M 8 2 0).both (dMulValues M 9 1 0 3))).some.some
  change M.Rel n U.carrier w (fun i v => ∃ x y, M.atPair a i x ∧ M.atPair b i y ∧ MulValues M U.mul x y v) at W
  obtain ⟨P,read⟩ := W.map (fun i hi => by
    have ax := A.2 _ hi
    have by' := B.2 _ hi
    refine ⟨_,product_mem U ax.1 by'.1,⟨_,_,ax.2,by'.2,(mul_values_iff U ax.1 by'.1).mpr rfl⟩,?_⟩
    rintro v _ ⟨x,y,xr,yr,pr⟩
    rw [← map_at A xr,← map_at B yr] at pr
    exact ((mul_values_iff U ax.1 by'.1).mp pr).symm)
  refine ⟨w,P,?_⟩
  intro i hi
  obtain ⟨x,y,xr,yr,pr⟩ := read _ hi
  rw [← map_at A xr,← map_at B yr] at pr
  exact ((mul_values_iff U (A.2 _ hi).1 (B.2 _ hi).1).mp pr).symm

theorem model_word_inverse (U : GroupCode M) {n a : M.obj} (A : M.Map a n U.carrier) :
    ∃ w, M.Map w n U.carrier ∧ ∀ i, M.mem i n → M.app w i = U.inverse (M.app a i) := by
  obtain ⟨w,W⟩ := M.relate n U.carrier (push a (M.env U.inv))
    (fun e => ∃ x, M.atPair (e 2) (e 0) x ∧ M.atPair (e 3) x (e 1)) (by sets16410)
  change M.Rel n U.carrier w (fun i v => ∃ x, M.atPair a i x ∧ M.atPair U.inv x v) at W
  obtain ⟨P,read⟩ := W.map (fun i hi => by
    have old := A.2 _ hi
    refine ⟨_,inverse_mem U old.1,⟨_,old.2,(U.unary.2 _ old.1).2⟩,?_⟩
    rintro v _ ⟨x,xr,xv⟩
    have hx : U.inverse x = v := map_at U.unary xv
    exact hx.symm.trans (congrArg U.inverse (map_at A xr)).symm)
  exact ⟨w,P,fun i hi => by
    obtain ⟨x,xr,xv⟩ := read _ hi
    exact (map_at U.unary xv).symm.trans (congrArg U.inverse (map_at A xr)).symm⟩

theorem model_gauge_shift {n w A : M.obj} (hn : M.mem n M.omega) (W : M.Map w (M.succ n) A) :
    ∃ a b, M.Map a n A ∧ M.Map b n A ∧
      (∀ i, M.mem i n → M.app a i = M.app w i) ∧
      ∀ i, M.mem i n → M.app b i = M.app w (M.succ i) := by
  obtain ⟨a,am,ar⟩ := restrict_map W (fun _ hi => (M.mem_succ _ _).mpr (.inl hi))
  obtain ⟨b,R⟩ := M.relate n A (M.env w)
    (fun e => ∃ j, j = M.succ (e 0) ∧ M.atPair (e 2) j (e 1)) (by sets16410)
  change M.Rel n A b (fun i v => ∃ j, j = M.succ i ∧ M.atPair w j v) at R
  obtain ⟨bm,br⟩ := R.map (fun i hi => by
    have old := W.2 _ (budget_succ_in_prefix hn hi)
    exact ⟨_,old.1,⟨_,rfl,old.2⟩,fun _ _ ⟨_,eq,read⟩ => (map_at W (eq ▸ read)).symm⟩)
  refine ⟨a,b,am,bm,ar,?_⟩
  intro i hi
  obtain ⟨j,eq,read⟩ := br _ hi
  exact (map_at W (eq ▸ read)).symm

theorem model_constant_word {A n x : M.obj} (xA : M.mem x A) :
    ∃ w, M.Map w n A ∧ ∀ i, M.mem i n → M.app w i = x := by
  obtain ⟨w,W⟩ := M.relate n A (M.env x) (fun e => e 1 = e 2) (D.equal M 1 5)
  change M.Rel n A w (fun _ v => v = x) at W
  exact ⟨w,W.map (fun _ _ => ⟨x,xA,rfl,fun _ _ p => p⟩)⟩

end IU16410.DouchaMixed
