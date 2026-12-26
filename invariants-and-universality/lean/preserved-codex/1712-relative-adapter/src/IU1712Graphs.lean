import IU1712Bridge
/-! Semantic checks on the actual code tests. A decoded graph and a
decoded copy satisfy the original ordinary predicates. No converse
from an arbitrary external embedding to membership in the extension
is asserted. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 2200000
noncomputable section
universe u
namespace IU1712.Code
open IUActualGroundForcing MixedBV.Ground ZFSet
open Cardinal Order EastonGround EastonBV SparseSpectrum MixedBV
open scoped Classical

open SimpleGraph
variable {r : Cardinal.{u}} {m : Arrow} {U D H E : ZFSet.{u}}
local notation "V" => DeltaCount.Stage r
local notation "L" => ord r.ord
local notation "tag" => atOrd r.ord

def graph (d : Shape L D) : SimpleGraph V where
  Adj i j := ZFSet.pair (tag i) (tag j) ∈ D
  symm := ⟨fun i j e => (d.2 _ (listed _ i) _ (listed _ j) e).2⟩
  loopless := ⟨fun i e => (d.2 _ (listed _ i) _ (listed _ i) e).1 rfl⟩

theorem degree_lt (fr : Frame U) (hl : L ∈ U) (d : Shape L D)
    (c : Cap U L L D) (x : V) : #((graph d).neighborSet x) < r := by
  obtain ⟨a,ha,R,_,k,h⟩ := c _ (listed _ x)
  obtain ⟨i,rfl⟩ := (Stage.ordinal_elements _ _).mp ha
  let b := i.toOrd.val
  let Y := (graph d).neighborSet x
  have step (y : Y) : ∃ j : b.ToType, ZFSet.pair (tag y.val) (atOrd b j) ∈ R := by
    obtain ⟨z,hz,e⟩ := h _ (listed _ y.val) y.property
    obtain ⟨j,rfl⟩ := (Stage.ordinal_elements b _).mp hz
    exact ⟨j,e⟩
  choose f hf using step
  have ht (y : Y) := fr.down (fr.down hl ha) (show atOrd b (f y) ∈ ord b from listed _ _)
  have inj : Function.Injective f := by
    intro y z e
    exact Subtype.ext (listed_inj _ ((k _ (fr.down hl (listed _ y.val)) _ (ht y)
      _ (fr.down hl (listed _ z.val)) _ (ht z) (hf y) (hf z)).mpr (congrArg _ e)))
  exact (mk_le_of_injective inj).trans_lt ((mk_toType b).trans_lt (Cardinal.lt_ord.mp i.toOrd.property))

theorem acyclic (fr : FiniteFrame U) (hl : L ∈ U) (d : Shape L D)
    (ac : Leaves U omega L D) : (graph d).IsAcyclic := by
  rw [isAcyclic_iff_free_cycleGraph]
  intro n hn
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' hn
  rintro ⟨f⟩
  let a (i : ULift.{u} (Fin (n+3))) := tag (f i.down)
  have ai : Function.Injective a := fun i j e => ULift.ext (f.injective (listed_inj _ e))
  have inside (i : ULift.{u} (Fin (n+3))) := fr.down hl (listed _ (f i.down))
  have sub : ∀ x ∈ ZFSet.range a, x ∈ L := by
    intro x hx
    obtain ⟨i,rfl⟩ := ZFSet.mem_range.mp hx
    exact listed _ (f i.down)
  obtain ⟨z,hz,k⟩ := ac _ (finite_range_mem fr a inside) sub (finite_into fr a ai inside)
    ⟨_,ZFSet.mem_range_self ⟨0⟩,rfl⟩
  obtain ⟨⟨i⟩,rfl⟩ := ZFSet.mem_range.mp hz
  have two : 1 < ((cycleGraph (n+3)).neighborFinset i).card :=
    show 1 < (cycleGraph (n+3)).degree i from by rw [cycleGraph_degree_three_le]; decide
  obtain ⟨y,hy,w,hw,ne⟩ := Finset.one_lt_card.mp two
  exact ne (f.injective (listed_inj _ (k _ (ZFSet.mem_range_self ⟨y⟩) _ (ZFSet.mem_range_self ⟨w⟩)
    (f.toHom.map_adj (by simpa using hy)) (f.toHom.map_adj (by simpa using hw)))))

theorem allowed (fr : FiniteFrame U) (hl : L ∈ U) (d : Legal m U omega L L D) :
    IU1712.Allowed m r (graph d.1) := by
  refine ⟨(mk_ord_toType r).le,degree_lt fr.toFrame hl d.1 d.2.1,?_⟩
  rintro rfl
  exact acyclic fr hl d.1 d.2.2

theorem near_walk (fr : Frame U) (hl : L ∈ U) (d : Shape L D) (x y : V) (n : ℕ) :
    Near U D (tag y) n (tag x) ↔ ∃ p : (graph d).Walk x y, p.length ≤ n := by
  induction n generalizing x with
  | zero =>
    rw [Near]
    constructor
    · intro e
      obtain rfl := listed_inj _ e
      exact ⟨.nil,le_rfl⟩
    · rintro ⟨p,hp⟩
      cases p
      · rfl
      · simp at hp
  | succ n ih =>
    rw [Near]
    constructor
    · rintro (h|⟨t,_,h,e⟩)
      · obtain ⟨p,hp⟩ := (ih x).mp h
        exact ⟨p,Nat.le_succ_of_le hp⟩
      · obtain ⟨i,rfl⟩ := (Stage.ordinal_elements _ _).mp (d.ends e).1
        obtain ⟨p,hp⟩ := (ih i).mp h
        exact ⟨.cons (Adj.symm (G := graph d) e) p,Nat.succ_le_succ hp⟩
    · rintro ⟨p,hp⟩
      cases p with
      | nil => exact .inl (Near.refl _ _ _ _)
      | @cons x i _ e p =>
        exact .inr ⟨_,fr.down hl (listed _ i),(ih i).mpr ⟨p,Nat.le_of_succ_le_succ hp⟩,
          Adj.symm e⟩

theorem fullValency (fr : Frame U) (hl : L ∈ U) (d : Shape L D) (h : Shape L H)
    (f : graph d ↪g graph h) (x : V)
    (b : Back U L D (tag x) L H (tag (f x))) :
    #((graph h).neighborSet (f x)) = #((graph d).neighborSet x) := by
  let A := (graph d).neighborSet x
  let C := (graph h).neighborSet (f x)
  have here (i : V) := fr.down hl (listed _ i)
  obtain ⟨R,_,k,rev⟩ := b
  have step (w : C) : ∃ z : A, ZFSet.pair (tag w.val) (tag z.val) ∈ R := by
    obtain ⟨z,hz,e,p⟩ := rev _ (listed _ w.val) w.property
    obtain ⟨i,rfl⟩ := (Stage.ordinal_elements _ _).mp hz
    exact ⟨⟨i,e⟩,p⟩
  choose g hg using step
  refine le_antisymm (mk_le_of_injective (f := g) ?_) ?_
  · intro y z e
    exact Subtype.ext (listed_inj _ ((k _ (here y.val) _ (here (g y).val) _ (here z.val)
      _ (here (g z).val) (hg y) (hg z)).mpr (congrArg (fun u : A => tag u.val) e)))
  · let p (z : A) : C := ⟨f z.val,f.map_adj_iff.mpr z.property⟩
    exact mk_le_of_injective (f := p) (fun _ _ e => Subtype.ext (f.injective (congrArg Subtype.val e)))

theorem receives (fr : FiniteFrame U) (hl : L ∈ U) (d : Shape L D) (h : Shape L H)
    (test : MapTest m U omega L D L H E) :
    IU1712.Receives m (graph d) (graph h) := by
  have here (i : V) := fr.down hl (listed _ i)
  have step (x : V) : ∃ i : V, ZFSet.pair (tag x) (tag i) ∈ E := by
    obtain ⟨z,hz,e⟩ := test.2.1 _ (listed _ x)
    obtain ⟨i,rfl⟩ := (Stage.ordinal_elements _ _).mp hz
    exact ⟨i,e⟩
  choose f hf using step
  have inj : Function.Injective f := fun i j e => listed_inj _
    ((test.1 _ (here i) _ (here (f i)) _ (here j) _ (here (f j)) (hf i) (hf j)).mpr (congrArg _ e))
  have along (x : V) := test.2.2 _ (listed _ x) _ (listed _ (f x)) (hf x)
  have signs (x y : V) := (along x).2 _ (listed _ y) _ (listed _ (f y)) (hf y)
  let g : graph d ↪g graph h := ⟨⟨f,inj⟩,fun {x y} => (signs x y).1.symm⟩
  refine ⟨g,?_,?_⟩
  · intro v x
    apply fullValency fr.toFrame hl d h g x
    have b := (along x).1
    cases m
    · exact (v rfl).elim
    · exact b
    · exact b
  · rintro rfl x y
    refine le_antisymm (le_iInf fun p => ?_) (le_iInf fun p => ?_)
    · have k := (p.map g.toHom).edist_le
      rw [Walk.length_map] at k
      exact k
    · have e := (signs y x).2 _ (von_mem (p.length+1))
      rw [steps_iff fr (here y) (here x),steps_iff fr (here (f y)) (here (f x)),
        near_walk fr.toFrame hl d,near_walk fr.toFrame hl h] at e
      obtain ⟨q,t⟩ := e.mpr ⟨p,le_rfl⟩
      exact q.edist_le.trans (by exact_mod_cast t)

end IU1712.Code
end
