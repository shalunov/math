import SuccessorSquare1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {X Y s K I S T : ZFSet.{u}}

/- The first row of each block marks occupation. This distinguishes
a label whose row is empty from an unused index. -/
def Tagged (M I s T Z x : ZFSet.{u}) :=
  ∃ n ∈ M, n ∈ I ∧ (∃ w ∈ M, w = pair n ∅ ∧ pair w ∅ ∈ Z) ∧
    ∃ w ∈ M, w = pair n one ∧ ∀ i ∈ M, i ∈ s → (pair w i ∈ Z ↔ pair x i ∈ T)

include B in
theorem Square.tag (b : Square M s) (hi : I ∈ M) (ht : T ∈ M)
    (d : DistinctRows X s T) (hm : S ∈ M) (sub : S ⊆ X) (k : Below M S I) :
    ∃ Z ∈ M, Z ⊆ prod (prod I s) s ∧ ∀ x ∈ X, x ∈ S ↔ Tagged M I s T Z x := by
  obtain ⟨F,hF,f⟩ := k
  have sm := b.mem
  have a := b.nat omega_zero
  have e : one.{u} ∈ s := b.nat (number_mem 1)
  have am := B.transitive sm a
  have em := B.transitive sm e
  let r := fun w i => ∃ y ∈ M, ∃ n ∈ M, pair y n ∈ F ∧
    ((w = pair n ∅ ∧ i = ∅) ∨ (w = pair n one ∧ pair y i ∈ T))
  let Z := relation (prod I s) s r
  have zm : Z ∈ M := B.rel (B.space.prod hi sm) sm (by unfold r; internal_def)
  have row (x) (xs : x ∈ S) (n) (ni : n ∈ I) (p : pair x n ∈ F) (i) (u : i ∈ s) :
      pair (pair n one) i ∈ Z ↔ pair x i ∈ T := by
    constructor
    · intro z
      obtain ⟨_,_,y,_,m,_,q,z⟩ := rel_mem.mp z
      rcases z with ⟨g,_⟩|⟨g,v⟩
      · exact (zero_ne_one (pair_inj.mp g).2.symm).elim
      rw [← (pair_inj.mp g).1] at q
      exact f.2 _ _ _ q p ▸ v
    intro v
    exact rel_mem.mpr ⟨pair_mem_prod.mpr ⟨ni,e⟩,u,_,B.transitive hm xs,_,B.transitive hi ni,
      p,.inr ⟨rfl,v⟩⟩
  refine ⟨Z,zm,fun _ h => (mem_sep.mp h).1,fun x hx => ⟨fun xs => ?_,?_⟩⟩
  · obtain ⟨n,p,_⟩ := f.1.2 _ xs
    have ni := (pair_mem_prod.mp (f.1.1 p)).2
    have nm := B.transitive hi ni
    exact ⟨n,nm,ni,⟨_,B.space.pairing nm am,rfl,rel_mem.mpr ⟨pair_mem_prod.mpr ⟨ni,a⟩,a,
      _,B.transitive hm xs,_,nm,p,.inl ⟨rfl,rfl⟩⟩⟩,_,B.space.pairing nm em,rfl,
      fun i _ u => row _ xs n ni p i u⟩
  rintro ⟨n,_,ni,⟨_,_,rfl,m⟩,_,_,rfl,h⟩
  obtain ⟨_,_,y,_,j,_,p,q⟩ := rel_mem.mp m
  rcases q with ⟨g,_⟩|⟨g,_⟩
  · rw [← (pair_inj.mp g).1] at p
    have ys := (pair_mem_prod.mp (f.1.1 p)).1
    have eq := d y (sub ys) x hx (fun i u =>
      (row _ ys _ ni p i u).symm.trans (h i (B.transitive sm u) u))
    exact eq ▸ ys
  exact (zero_ne_one (pair_inj.mp g).2).elim

include B in
theorem StepBound.subsets (h : StepBound M s K) (hx : X ∈ M) (hy : Y ∈ M)
    (hi : I ∈ M) (ix : Below M I s) (k : Below M X K)
    (a : ∀ S ∈ Y, S ⊆ X ∧ Below M S I) : Below M Y K := by
  obtain ⟨T,ht,d⟩ := h.labels B hx k
  have sm := h.base.mem
  have a₀ := B.transitive B.nat omega_zero
  have a₁ := B.transitive B.bits one_digit
  have pm := B.space.prod hi sm
  have gm := B.space.prod pm sm
  have b := B.idBound sm
  have u := h.base.mul B pm sm (h.base.mul B hi sm ix b) b
  obtain ⟨V,v⟩ := B.space.power gm
  let q := fun Z S : ZFSet.{u} => ∀ x ∈ M, x ∈ X → (x ∈ S ↔ Tagged M I s T Z x)
  have m : relation V Y q ∈ M := B.rel v.1 hy (by unfold q Tagged; internal_def)
  refine h.pack B hy gm u v m ?_ ?_
  · intro S w
    obtain ⟨Z,zm,sub,f⟩ := h.base.tag B hi ht d (B.transitive hy w) (a _ w).1 (a _ w).2
    exact ⟨Z,(v.2 Z).mpr ⟨zm,sub⟩,fun x _ => f x⟩
  intro Z _ S sw S' sw' p p'
  have eq (x) (e : x ∈ X) := (p x (B.transitive hx e) e).trans (p' x (B.transitive hx e) e).symm
  exact ZFSet.ext fun x => ⟨fun z => (eq x ((a _ sw).1 z)).mp z,
    fun z => (eq x ((a _ sw').1 z)).mpr z⟩

end IU1634.Internal
