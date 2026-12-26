import IU863Dyadic
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2200000
set_option maxRecDepth 3300

open IU823FO Classical
namespace IU863
universe u
variable {M : Model.{u}}
noncomputable section

open Machine

def pack (M : Model.{u}) (P : M.obj) (n : N M) :=
  iter 0 (fun i t => cp t (val M P i)) n

theorem pack_step (P : M.obj) (n : N M) :
    pack M P (S n) = cp (pack M P n) (val M P n) :=
  iter_succ _ (s:=fun i t => cp t (val M P i)) (fun a b => b.cp (.val (.const _) a)) _

theorem pack_eq {P Q : M.obj} {n : N M} (e : pack M P n = pack M Q n) :
    ∀ j, j < n → val M P j = val M Q j := by
  apply D.ind (r:=fun k => pack M P k = pack M Q k →
    ∀ j, j < k → val M P j = val M Q j) _ _ _ n e
  · unfold pack; fx
  · exact fun _ i hi => (lt0 i hi).elim
  · intro i ih eq j hj
    rw [pack_step,pack_step] at eq
    rcases ltS.mp hj with rfl|h
    · exact (cp_inj eq).2
    · exact ih (cp_inj eq).1 j h

private theorem cpeq {a b c d : N M} :
    cp a b = cp c d ↔ a = c ∧ b = d :=
  ⟨cp_inj,by rintro ⟨rfl,rfl⟩; rfl⟩
private theorem seqv {a b : N M} : S a = S b ↔ a = b :=
  ⟨injS,congrArg S⟩
private theorem zs (a : N M) : (0 : N M) ≠ S a := Ne.symm (sn a)
private theorem one : (1 : N M) = S 0 := rfl

set_option maxHeartbeats 9000000 in
theorem row_unique {o t u : Fn M} {F G : M.obj} {n r : N M}
    (h : Row o F n r t) (k : Row o G n r u)
    (prev : ∀ i, i < n → entry M F i = entry M G i) : t = u := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨a,rfl,rfl⟩|
    ⟨j,hj,⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,w⟩⟩|
    ⟨j,l,hj,hl,⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩|⟨j,l,m,hj,hl,hm,rfl,rfl⟩ <;>
    simp only [Row,cpeq,one,seqv,zs,sn,and_false,true_and,false_and,or_false,false_or,
      exists_false] at k
  · exact k.symm
  · exact k.symm
  · obtain ⟨_,rfl,e⟩ := k; exact e.symm
  · obtain ⟨_,_,rfl,e⟩ := k; rw [prev j hj,e]
  · obtain ⟨_,_,rfl,e⟩ := k; rw [prev j hj,e]
  · obtain ⟨_,_,rfl,e⟩ := k; rw [prev j hj,e]
  · obtain ⟨_,_,rfl,e⟩ := k
    rw [prev j hj] at w
    funext i
    exact Smallest.eq (P:=fun z => entry M G j (cp i z) = 0) (w i) (e i)
  · obtain ⟨_,_,_,_,⟨rfl,rfl⟩,e⟩ := k; rw [prev j hj,prev l hl,e]
  · obtain ⟨_,_,_,_,⟨rfl,rfl⟩,e⟩ := k; rw [prev j hj,prev l hl,e]
  · obtain ⟨_,_,_,_,⟨rfl,rfl⟩,e⟩ := k; rw [prev j hj,prev l hl,e]
  · obtain ⟨_,_,_,_,_,_,⟨rfl,rfl,rfl⟩,e⟩ := k; rw [prev j hj,prev l hl,prev m hm,e]

theorem execution_unique {o : Fn M} {F G P Q : M.obj} {n : N M}
    (e : pack M P n = pack M Q n) (h : Execution o n P F) (u : Execution o n Q G) :
    ∀ i, i < n → entry M F i = entry M G i := by
  suffices ∀ m : N M, ∀ i, i < m → i < n → entry M F i = entry M G i from
    fun i l => this n i l l
  intro m
  apply D.ind (r:=fun j => ∀ i, i < j → i < n → entry M F i = entry M G i)
      _ (fun i hi => (lt0 _ hi).elim) _ m
  · unfold entry; fg
  intro j ih i hi hn
  rcases ltS.mp hi with rfl|hj
  · have d := (h i hn).2
    rw [pack_eq e i hn] at d
    exact row_unique d (u i hn).2 (fun l hl => ih l hl (trans hl hn))
  · exact ih i hj hn

/-- The code contains exactly a length, instruction list and output
    register. All table values are quantified inside the model. -/
def Result (o : Fn M) (c i y : N M) :=
  ∃ (n k : N M) (P F : M.obj),
    c = cp n (cp k (pack M P n)) ∧ k < n ∧
    Program M n P ∧ Execution o n P F ∧ y = entry M F k i

theorem result_unique {o : Fn M} {c i y z : N M}
    (h : Result o c i y) (u : Result o c i z) : z = y := by
  obtain ⟨n,k,P,F,rfl,hk,_,e,rfl⟩ := h
  obtain ⟨m,l,Q,G,p,_,_,d,rfl⟩ := u
  obtain ⟨rfl,t⟩ := cp_inj p
  obtain ⟨rfl,s⟩ := cp_inj t
  rw [execution_unique s e d k hk]

variable {Γ : Type u} {A : Ctx M Γ}
theorem row_context {o : Fn M} (ho : Inside o) {f : Γ → M.obj} {i j : Γ → N M}
    (hf : V A f) (hi : Num A i) (hj : Num A j) :
    D A (fun a => Row o (f a) (i a) (j a) (entry M (f a) (i a))) := by
  obtain ⟨g,rfl⟩ := ho.repr
  unfold Row entry; fx

theorem exec_def {o : Fn M} (ho : Inside o) {f g : Γ → M.obj} {n : Γ → N M}
    (hn : Num A n) (hg : V A g) (hf : V A f) :
    D A (fun a => Execution o (n a) (g a) (f a)) := by
  unfold Execution
  apply D.allN; apply D.imp; · fg
  apply D.and
  · unfold entry; fg
  · apply row_context ho <;> fg

theorem result_def {o : Fn M} (ho : Inside o) {c i y : Γ → N M}
    (hc : Num A c) (hi : Num A i) (hy : Num A y) :
    D A (fun a => Result o (c a) (i a) (y a)) := by
  unfold Result Program IU16410.Sets.atPair pack entry
  repeat' first | with_reducible apply exec_def ho | fo4

def roster (o : Fn M) (p : N M) := pick 0 (Result o (lo p) (hi p))

theorem roster_internal {o : Fn M} (ho : Inside o) : Inside (roster o) := by
  apply graph_exists
  apply Num.pick (r:=fun a y => Result o (lo (asN M a)) (hi (asN M a)) y)
  apply result_def ho <;> fd

theorem roster_hit {r s : Real M} (h : TLe s r) :
    ∃ c, ∀ i, bit s i = roster (bit r) (cp c i) := by
  obtain ⟨_,n,k,P,F,_,hk,hp,he,e⟩ := (degree_order_iff s r).mp h
  refine ⟨cp n (cp k (pack M P n)),fun i => ?_⟩
  unfold roster; rw [lo_cp,hi_cp]
  have d : Result (bit r) (cp n (cp k (pack M P n))) i (bit s i) :=
    ⟨n,k,P,F,rfl,hk,hp,he,congrFun e i⟩
  exact (pick_spec d (fun _ v => result_unique d v)).symm

theorem lower_cone_null (r : Real M) : AE (fun s => ¬ TLe s r) :=
  null_roster _ (roster_internal (bitIn r)) (fun _ h => roster_hit (not_not.mp h))

theorem singleton_null (r : Real M) : AE (fun s => degree s ≠ degree r) :=
  (lower_cone_null r).mono (fun s h eq => h (((degree_eq s r).mp eq).1))

end
end IU863
