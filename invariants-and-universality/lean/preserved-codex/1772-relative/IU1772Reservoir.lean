import IU1772Syntax
/-! Compositional names before generic choice, including the actual function space. The power operation retains only the subsets present in the extension. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 1800000
noncomputable section
universe u
namespace MixedBV.Ground.Relative
open IUActualGroundForcing ZFSet
variable {M : ZFSet.{u}} (P : InternalForcing M)


structure Code where
  raw : ZFSet.{u}
  inside : raw ∈ M
  hereditary : HereditaryName P raw

namespace Code
variable {P} (B : GroundZF M) (a b : Code P) {G : Set P.Conditions}
def get (G : Set P.Conditions) : ZFSet.{u} := val P G a.raw

theorem mem (G : Set P.Conditions) : a.get G ∈ extension P G :=
  (mem_extension P G _).mpr ⟨a.raw,a.inside,a.hereditary,rfl⟩

def old (P : InternalForcing M) {x : ZFSet.{u}} (hx : x ∈ M) : Code P :=
  ⟨checkName P x,checkName_mem P (B.basic.checkFragment P) hx,hereditary_checkName P x⟩

theorem old_get {x : ZFSet.{u}} (hx : x ∈ M) (hG : Generic P G) :
    (old B P hx).get G = x := val_checkName P G hG.nonempty x

def join : Code P :=
  ⟨a.raw ∪ b.raw,(B.basic.checkFragment P).union a.inside b.inside,
    (union_name (G := ∅) a.hereditary b.hereditary).1⟩

theorem join_get (G : Set P.Conditions) : (join B a b).get G = a.get G ∪ b.get G :=
  (union_name (G := G) a.hereditary b.hereditary).2

def power : Code P :=
  let h := power_name B a.inside a.hereditary
  ⟨h.choose,h.choose_spec.1,h.choose_spec.2.1⟩

theorem power_get (hG : Generic P G) :
    Pow (extension P G) (a.get G) ((power B a).get G) :=
  (power_name B a.inside a.hereditary).choose_spec.2.2 hG

def args : Nat → ZFSet.{u} := push a.raw (fun _ => b.raw)

theorem args_names : Names P (args a b) :=
  Names.more (w := fun _ => b.raw) (fun _ => ⟨b.inside,b.hereditary⟩) a.inside a.hereditary

variable (t : Code P) (φ : Sentence)

def pick : Code P :=
  let h := separate_name B (pool P B t.inside).choose_spec t.hereditary (args_names a b) φ
  ⟨h.choose,h.choose_spec.1,h.choose_spec.2.2.1⟩

theorem pick_get (hG : Generic P G) (z : ZFSet.{u}) :
    z ∈ (pick B a b t φ).get G ↔ z ∈ t.get G ∧
      Holds (extension P G) (push z (push (a.get G) (fun _ => b.get G))) φ := by
  have h := (separate_name B (pool P B t.inside).choose_spec t.hereditary
    (args_names a b) φ).choose_spec.2.2.2 hG z
  have e : (fun i => val P G (args a b i)) = push (a.get G) (fun _ => b.get G) := by
    funext i; cases i <;> rfl
  rw [e] at h
  exact h

def cross : Code P :=
  pick B a b (power B (power B (join B a b))) (productCode (ground_space P B))

theorem cross_get (hG : Generic P G) :
    (cross B a b).get G = prod (a.get G) (b.get G) := by
  have U := generic_space B hG
  have h := power_get B (join B a b) hG
  rw [join_get] at h
  have q := power_get B (power B (join B a b)) hG
  apply ZFSet.ext
  intro z
  rw [cross,pick_get B a b _ _ hG]
  have spec (hz : z ∈ extension P G) : Holds (extension P G)
      (push z (push (a.get G) (fun _ => b.get G))) (productCode (ground_space P B)) ↔
      z ∈ prod (a.get G) (b.get G) :=
    product_spec _ U ((two (a.mem G) (b.mem G)).cons hz)
  constructor
  · exact fun e => (spec (U.down q.1 e.1)).mp e.2
  intro hz
  have zm := U.down (U.prod (a.mem G) (b.mem G)) hz
  refine ⟨(q.2 z).mpr ⟨zm,?_⟩,(spec zm).mpr hz⟩
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_prod.mp hz
  intro s hs
  refine (h.2 s).mpr ⟨U.down zm hs,?_⟩
  rcases mem_pair.mp hs with rfl|rfl
  · intro w hw
    rw [mem_singleton.mp hw]
    exact mem_union.mpr (.inl hx)
  · intro w hw
    rcases mem_pair.mp hw with rfl|rfl
    · exact mem_union.mpr (.inl hx)
    · exact mem_union.mpr (.inr hy)

def seq : Code P := pick B a b (power B (cross B a b)) (funcCode (ground_space P B))

theorem seq_get (hG : Generic P G) :
    Sequences (extension P G) (a.get G) (b.get G) ((seq B a b).get G) := by
  have U := generic_space B hG
  have q := power_get B (cross B a b) hG
  rw [cross_get B a b hG] at q
  refine ⟨(seq B a b).mem G,fun z => ?_⟩
  rw [seq,pick_get B a b _ _ hG,q.2]
  have spec (hz : z ∈ extension P G) : Holds (extension P G)
      (push z (push (a.get G) (fun _ => b.get G))) (funcCode (ground_space P B)) ↔
      IsFunc (a.get G) (b.get G) z :=
    func_spec _ U ((two (a.mem G) (b.mem G)).cons hz)
  exact ⟨fun e => ⟨e.1.1,(spec e.1.1).mp e.2⟩,fun e => ⟨⟨e.1,e.2.1⟩,(spec e.1).mpr e.2⟩⟩
end Code

end MixedBV.Ground.Relative
end
