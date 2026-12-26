import IU823Scope
open IU16410 IU823FO IU823FO.Machine
noncomputable section
namespace IU222FO
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 1600000
set_option maxRecDepth 3500
variable {Γ : Type u} {A : Ctx M Γ}

/- Decode one instruction against a common prefix of the evaluation table.
   No well-foundedness of the external ordering of M.omega is required. -/
private def op (o : Fn M) (L : N M → Fn M) (r x : N M) :=
  let a := lo r
  let b := hi r
  let j := lo b
  let k := hi b
  if a = 0 then o x else
  if a = 1 then x else
  if a = S 1 then b else
  if a = S (S 1) then S (L b x) else
  if a = S (S (S 1)) then lo (L b x) else
  if a = S (S (S (S 1))) then hi (L b x) else
  if a = S (S (S (S (S 1)))) then
    pick 0 (Smallest (fun i => L b (cp x i) = 0)) else
  if a = S (S (S (S (S (S 1))))) then L j (L k x) else
  if a = S (S (S (S (S (S (S 1)))))) then cp (L j x) (L k x) else
  if a = S (S (S (S (S (S (S (S 1))))))) then
    iter (L j (lo x)) (fun i w => L k (cp (lo x) (cp i w))) (hi x) else
  if L j x = 0 then L (lo k) x else L (hi k) x

private theorem s_eq (x y : N M) : S x = S y ↔ x = y := ⟨injS,congrArg _⟩
private theorem one : (1 : N M) = S 0 := rfl
private theorem zs (x : N M) : (0 : N M) ≠ S x := Ne.symm (sn x)

private theorem decode_row {o t : Fn M} {F : M.obj} {i r : N M}
    (L : N M → Fn M) (e : ∀ j, j < i → L j = entry M F j)
    (h : Row o F i r t) : t = op o L r := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨b,rfl,rfl⟩|
    ⟨j,hj,⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,hm⟩⟩|
    ⟨j,k,hj,hk,⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩|⟨j,k,l,hj,hk,hl,rfl,rfl⟩
  all_goals
    funext x
    simp only [op,lo_cp,hi_cp,one,s_eq,sn,zs,ite_true,ite_false]
  all_goals try rw [e j hj]
  all_goals try rw [e k hk]
  all_goals try rw [e l hl]
  exact (pick_spec (b:=0) (p:=Smallest (fun v => entry M F j (cp x v) = 0))
    (y:=t x) (hm x) (fun _ h' => h'.eq (hm x))).symm

theorem execution_unique {o : Fn M} {P Q F G : M.obj} {n : N M}
    (p : ∀ i, i < n → val M P i = val M Q i)
    (f : ∀ i, i < n → Row o F i (val M P i) (entry M F i))
    (g : ∀ i, i < n → Row o G i (val M Q i) (entry M G i))
    (k) (hk : k < n) : entry M F k = entry M G k := by
  funext x
  apply byContradiction
  intro ne
  obtain ⟨i,⟨hi,y,hy⟩,h⟩ := least (P:=fun i => i < n ∧ ∃ y, entry M F i y ≠ entry M G i y)
    (by unfold entry; fx) ⟨k,hk,x,ne⟩
  have eq : ∀ j, j < i → entry M F j = entry M G j :=
    fun j hj => funext fun z => byContradiction fun e => h j hj ⟨trans hj hi,z,e⟩
  have u := decode_row (entry M F) (fun _ _ => rfl) (f i hi)
  have v := decode_row (entry M F) eq (g i hi)
  rw [p i hi] at u
  exact hy (congrFun (u.trans v.symm) y)
end IU222FO
