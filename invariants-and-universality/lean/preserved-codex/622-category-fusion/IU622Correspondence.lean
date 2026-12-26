import IU622OrderedAggregate
import IU823Runs
open IU16410 IU823FO Classical
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
universe u
namespace IU622F
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {i j k l r : Γ → N M} {f g : Γ → M.obj}

/-- Forget the graph application axiom. The membership language,
the entire domain and all Skolem symbols stay the same. -/
def model {B : Sets.{u}} (Z : IU622.ZF B) : Model.{u} :=
  ⟨B,Z.ext,Z.empty,Z.pair,Z.union,Z.power,Z.infinity,Z.foundation,Z.separation,Z.replacement⟩

/-- IU823FO imposes no constraint on app. Interpret it by the unique
graph reader. This does not change membership, any set or any ordinal. -/
abbrev native (M : Model.{u}) : Sets.{u} := { M.toSets with app := read M }

theorem zf (M : Model.{u}) : IU622.ZF (native M) :=
  ⟨M.ext,M.empty_spec,M.pair_spec,M.union_spec,M.power_spec,M.infinity,M.foundation,
    M.separation,M.replacement,fun _ _ _ h u => pick_spec h u⟩

theorem same_mem (M : Model.{u}) (x y : M.obj) : (native M).mem x y ↔ M.mem x y := Iff.rfl
theorem same_ord (M : Model.{u}) (x : M.obj) : (native M).Ordinal x ↔ M.Ordinal x := Iff.rfl
theorem same_omega (M : Model.{u}) : (native M).omega = M.omega := rfl

theorem maps_eq {B : Sets.{u}} (Z : IU622.ZF B) (a b p : B.obj) :
    (native (model Z)).Map p a b ↔ B.Map p a b :=
  (IU622.graph_iff (zf _) _ _ _).symm.trans (IU622.graph_iff Z _ _ _)

theorem graph_map {a : Fn M} {p : M.obj} (g : Graph a p) :
    (native M).Map p M.omega M.omega := by
  apply (IU622.graph_iff (zf M) _ _ _).mp
  constructor
  · intro t ht
    obtain ⟨i,rfl⟩ := (g _).mp ht
    exact ⟨_,_,i.ok,rfl⟩
  · intro x hx
    let i : N M := ⟨x,hx⟩
    refine ⟨_,(a i).ok,(g _).mpr ⟨i,rfl⟩,?_⟩
    intro z hz
    obtain ⟨k,hk⟩ := (g _).mp hz
    obtain ⟨e,b⟩ := op_inj hk
    have h : i = k := N.ext e
    subst k
    exact b

theorem map_graph {p : M.obj} (h : (native M).Map p M.omega M.omega) :
    Graph (val M p) p := by
  have e : ∀ i : N M, (val M p i).v = read M p i.v := by
    intro i
    have hi : M.mem (read M p i.v) M.omega := (h.2 _ i.ok).1
    simp [val,asN,hi]
  intro t
  constructor
  · intro k
    obtain ⟨x,hx,rfl⟩ := h.1 _ k
    refine ⟨⟨x,hx⟩,?_⟩
    rw [e]; rfl
  · rintro ⟨i,rfl⟩
    rw [e]
    exact (h.2 _ i.ok).2

theorem binary {x : M.obj} : M.mem x M.two ↔ x = M.empty ∨ x = M.one := by
  change (native M).mem x ((native M).succ M.one) ↔ _
  rw [IU622.mem_succ (zf M)]
  change ((native M).mem x ((native M).succ M.empty) ∨ x = M.one) ↔ _
  rw [IU622.mem_succ (zf M)]
  exact or_congr (or_iff_right (M.empty_spec x)) Iff.rfl

def cantor (x : Real M) := graphOf (bit x)
def realOf (M : Model.{u}) (p : M.obj) := tape (val M p)

theorem cantor_graph (x : Real M) : Graph (bit x) (cantor x) := (bitIn x).graph

theorem cantor_ok (x : Real M) : (native M).Map (cantor x) M.omega M.two := by
  have h := graph_map (cantor_graph x)
  refine ⟨h.1,?_⟩
  intro i hi
  have e := (IU622.value (zf M) h (x:=i) (y:=(bit x ⟨i,hi⟩).v)
    ((cantor_graph x _).mpr ⟨⟨i,hi⟩,rfl⟩)).2
  refine ⟨?_,(h.2 i hi).2⟩
  rw [← e]
  apply binary.mpr
  unfold bit
  split
  · exact .inr rfl
  · exact .inl rfl

theorem real_cantor (x : Real M) : realOf M (cantor x) = x := by
  unfold realOf
  rw [(cantor_graph x).fun_eq]
  exact Real.by_bit fun i => ((bitIn x).bit_tape i).trans (bit_bool _ _)

theorem cantor_real {p : M.obj} (h : (native M).Map p M.omega M.two) :
    cantor (realOf M p) = p := by
  have h' := IU622.enlarge (M:=native M) h (c:=M.omega) (by
    intro k hk
    rcases binary.mp hk with rfl|rfl
    · exact M.infinity.1.1
    · exact M.infinity.1.2 _ M.infinity.1.1)
  have g := map_graph h'
  have eq : bit (realOf M p) = val M p := by
    funext i
    rw [realOf,(show Inside (val M p) from ⟨_,g⟩).bit_tape]
    have e := (IU622.value (zf M) h' (x:=i.v) (y:=(val M p i).v) ((g _).mpr ⟨i,rfl⟩)).2
    have t := (h.2 i.v i.ok).1
    rw [← e] at t
    rcases binary.mp t with k|k
    · rw [show val M p i = 0 from N.ext k]; simp
    · rw [show val M p i = 1 from N.ext k]; simp
  unfold cantor
  rw [eq]
  exact (Inside.graph (show Inside (val M p) from ⟨_,g⟩)).eq g

theorem graph_code {C : M.obj} (hc : ∀ r, M.mem r C ↔ (native M).Map r M.omega M.two) (p : M.obj) :
    M.mem p C ↔ ∃ x : Real M, p = cantor x := by
  exact ⟨fun h => ⟨_,(cantor_real ((hc _).mp h)).symm⟩,by
    rintro ⟨x,rfl⟩; exact (hc _).mpr (cantor_ok x)⟩

theorem agree_bits {x y : Real M} (n : N M) :
    IU622.Agree (native M) (cantor x) (cantor y) n.v ↔ ∀ i, i < n → bit x i = bit y i := by
  constructor
  · intro h i hi
    have p := (h _ hi _).mp ((cantor_graph x _).mpr ⟨i,rfl⟩)
    obtain ⟨j,hj⟩ := (cantor_graph y _).mp p
    obtain ⟨a,b⟩ := op_inj hj
    have r : i = j := N.ext a
    subst j
    exact N.ext b
  · intro h i hi t
    let j : N M := ⟨i,IU622.nat_sub (zf M) _ n.ok i hi⟩
    have rel (r : Real M) : M.atPair (cantor r) i t ↔ t = (bit r j).v := by
      constructor
      · intro p
        obtain ⟨k,hk⟩ := (cantor_graph r _).mp p
        obtain ⟨a,b⟩ := op_inj hk
        have q : j = k := N.ext a
        subst k; exact b
      · rintro rfl
        exact (cantor_graph r _).mpr ⟨j,rfl⟩
    exact (rel x).trans ((h j hi) ▸ (rel y).symm)

end IU622F
