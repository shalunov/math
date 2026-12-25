module
public import IU156ThreeCollect
public import IU156PairTransfer
public import IU156GroupLaws

/-! Theorem 15.6.1, p. 302. Test the central remainder with one increasing
triple at a time. Word functions collect simultaneously in both groups. -/
@[expose] public section
open scoped commutatorElement Classical
universe u
namespace IU.Root.Ch17.JointGroups.Boundary.GroupThree
noncomputable section

variable {G H : Type u} [Group G] [Group H]

private theorem image_one {A : Type u} [CommGroup A] (m : A →* G)
    (s : Finset Index) (b : Index → A) (h : ∀ i ∈ s, m (b i) = 1) :
    m (∏ i ∈ s, b i) = 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,map_mul,h i (Finset.mem_insert_self _ _),one_mul]
    exact ih (fun j hj => h j (Finset.mem_insert_of_mem hj))

private theorem image_single {A : Type u} [CommGroup A] (m : A →* G)
    (s : Finset Index) (b : Index → A) (i : Index) (hi : i ∈ s)
    (h : ∀ j, j ≠ i → m (b j) = 1) : m (∏ j ∈ s, b j) = m (b i) := by
  rw [← Finset.mul_prod_erase s b hi,map_mul,
    image_one m _ b (fun j hj => h j (Finset.mem_erase.mp hj).1),mul_one]

def probe (a b c : G) (i : Index) (t : ℕ) : G :=
  if t = i.val.1 then a else if t = i.val.2.1 then b else if t = i.val.2.2 then c else 1

theorem probe_self (a b c : G) (i : Index) : val (probe a b c i) i = ⁅⁅a,b⁆,c⁆ := by
  obtain ⟨h,k⟩ := i.property
  simp [val,probe,h.ne',k.ne',(h.trans k).ne']

theorem probe_other (a b c : G) (i j : Index) (h : j ≠ i) : val (probe a b c i) j = 1 := by
  have ha (n : ℕ) (hn : probe a b c i n ≠ 1) :
      n = i.val.1 ∨ n = i.val.2.1 ∨ n = i.val.2.2 := by
    by_contra! H
    exact hn (by simp [probe,H.1,H.2.1,H.2.2])
  unfold val
  by_cases hx : probe a b c i j.val.1 = 1
  · rw [hx,commutatorElement_one_left,commutatorElement_one_left]
  by_cases hy : probe a b c i j.val.2.1 = 1
  · rw [hy,commutatorElement_one_right,commutatorElement_one_left]
  by_cases hz : probe a b c i j.val.2.2 = 1
  · rw [hz,commutatorElement_one_right]
  exfalso
  have hx' := ha _ hx
  have hy' := ha _ hy
  have hz' := ha _ hz
  obtain ⟨hi,hi'⟩ := i.property
  obtain ⟨hj,hj'⟩ := j.property
  exact h (Subtype.ext (Prod.ext (by omega) (Prod.ext (by omega) (by omega))))

local instance centerGroup : CommGroup (Subgroup.center G) where
  __ := (inferInstance : Group (Subgroup.center G))
  mul_comm x y := Subtype.ext (Subgroup.mem_center_iff.mp y.property x)

set_option maxHeartbeats 800000 in
theorem transfer_word (he : ∀ x y : G, ⁅⁅x,y⁆,y⁆ = 1)
    (a b c : G) (hne : ⁅⁅a,b⁆,c⁆ ≠ 1)
    (heH : ∀ x y : H, ⁅⁅x,y⁆,y⁆ = 1) (hH : ∀ x : H, x ^ (3:ℕ) = 1)
    (p : GroupWord) (hp : ∀ v : ℕ → G, p.eval v = 1) (w : ℕ → H) :
    p.eval w = 1 := by
  have ho : orderOf ⁅⁅a,b⁆,c⁆ = 3 := orderOf_eq_prime (Levi.cube he a b c) hne
  obtain ⟨h1,h2⟩ := pair_laws he a b c ho hH p hp
  let A := (ℕ → G × H) → G × H
  let gen : ℕ → A := fun i v => v i
  have hg (x y : A) : ⁅⁅x,y⁆,y⁆ = 1 := by
    funext v
    exact Prod.ext (he (x v).1 (y v).1) (heH (x v).2 (y v).2)
  have hr := collect gen hg p (fun i x => funext fun v => h1 i (x v))
    (fun i j hij x y => funext fun v => h2 i j hij (x v) (y v))
  obtain ⟨s,n,hn⟩ := collect_triples gen hg _ hr
  let bval (i : Index) := centralVal gen hg i ^ n i
  have hcoeff (i : Index) (hi : i ∈ s) : ⁅⁅a,b⁆,c⁆ ^ n i = 1 := by
    let v : ℕ → G × H := fun l => (probe a b c i l,1)
    let m : A →* G := (MonoidHom.fst G H).comp (Pi.evalMonoidHom _ v)
    let m' := m.comp (Subgroup.center A).subtype
    have hu (j : Index) : m' (bval j) = val (probe a b c i) j ^ n j := by
      unfold bval
      rw [map_zpow]
      rfl
    have e := congrArg m (hn s (by exact fun _ h => h))
    rw [GroupWord.eval_map,hp] at e
    change 1 = m' (∏ j ∈ s, bval j) at e
    rw [image_single m' s bval i hi (fun j hj => by
      rw [hu,probe_other _ _ _ _ _ hj,one_zpow]),hu,probe_self] at e
    exact e.symm
  let v : ℕ → G × H := fun l => (1,w l)
  let m : A →* H := (MonoidHom.snd G H).comp (Pi.evalMonoidHom _ v)
  let m' := m.comp (Subgroup.center A).subtype
  have e := congrArg m (hn s (by exact fun _ h => h))
  rw [GroupWord.eval_map] at e
  change p.eval w = m' (∏ j ∈ s, bval j) at e
  rw [e]
  apply image_one
  intro i hi
  unfold bval
  rw [map_zpow]
  exact triple_dvd _ ho _ (hcoeff i hi) _ (hH _)

theorem transfer {E : Set (GroupWord × GroupWord)}
    (he : ∀ x y : G, ⁅⁅x,y⁆,y⁆ = 1)
    (a b c : G) (hne : ⁅⁅a,b⁆,c⁆ ≠ 1) (hG : GroupModels E G)
    (heH : ∀ x y : H, ⁅⁅x,y⁆,y⁆ = 1) (hH : ∀ x : H, x ^ (3:ℕ) = 1) :
    GroupModels E H := by
  intro e h v
  exact (GroupLaws.rel_iff e v).mp (transfer_word he a b c hne heH hH (GroupLaws.rel e)
    (fun t => (GroupLaws.rel_iff e t).mpr (hG e h t)) v)

#print axioms transfer_word
#print axioms transfer
end
end IU.Root.Ch17.JointGroups.Boundary.GroupThree
