import IU641Range
open IU16410 IU823FO
noncomputable section
namespace IU641.FO
universe u
open Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 5500
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}


def t1 (M : Model.{u}) (x : M.obj) := M.singleton (M.ordered M.empty x)
def t2 (M : Model.{u}) (x y : M.obj) := M.pair (M.ordered M.empty x) (M.ordered M.one y)

theorem one_ne_zero (M : Model.{u}) : M.one ≠ M.empty := by
  intro e
  exact ne_of_lt (next (0 : N M)) (N.ext e.symm)

theorem read_left (M : Model.{u}) (x y : M.obj) : read M (t2 M x y) M.empty = x := by
  apply pick_spec (p:=M.atPair (t2 M x y) M.empty)
  · exact (M.pair_spec _ _ _).mpr (.inl rfl)
  intro z hz
  rcases (M.pair_spec _ _ _).mp hz with a|a
  · exact (op_inj (M:=M) a).2
  · exact (one_ne_zero M (op_inj (M:=M) a).1.symm).elim

def unaryDom (M : Model.{u}) (X : M.obj) :=
  pick M.empty fun B => ∀ t, M.mem t B ↔ ∃ x, M.mem x X ∧ t = t1 M x

def binaryDom (M : Model.{u}) (X : M.obj) :=
  pick M.empty fun B => ∀ t, M.mem t B ↔ ∃ x y, M.mem x X ∧ M.mem y X ∧ x ≠ y ∧ t = t2 M x y

theorem unary_spec (M : Model.{u}) (X t : M.obj) :
    M.mem t (unaryDom M X) ↔ ∃ x, M.mem x X ∧ t = t1 M x := by
  apply pick_set
  apply replace
  unfold t1 Sets.singleton
  fo

theorem binary_spec (M : Model.{u}) (X t : M.obj) :
    M.mem t (binaryDom M X) ↔ ∃ x y, M.mem x X ∧ M.mem y X ∧ x ≠ y ∧ t = t2 M x y := by
  apply pick_set
  let p (z : M.obj) := ∃ x y, M.mem x X ∧ M.mem y X ∧ x ≠ y ∧ z = t2 M x y
  let W := M.sUnion (M.pair M.omega X)
  obtain ⟨B,b⟩ := sep (M.power (M.power (M.power W))) (p:=p) (by unfold p t2; fo)
  refine ⟨B,fun z => (b z).trans ⟨And.right,fun h => ⟨?_,h⟩⟩⟩
  obtain ⟨x,y,hx,hy,_,rfl⟩ := h
  have bd (n : N M) (x) (e : M.mem x X) :
      M.mem (M.ordered n.v x) (M.power (M.power W)) := by
    have a : M.mem n.v W :=
      (M.union_spec _ _).mpr ⟨_,(M.pair_spec _ _ _).mpr (.inl rfl),n.ok⟩
    have c : M.mem x W :=
      (M.union_spec _ _).mpr ⟨_,(M.pair_spec _ _ _).mpr (.inr rfl),e⟩
    apply (M.power_spec _ _).mpr
    intro u hu
    rcases (M.pair_spec _ _ _).mp hu with rfl|rfl <;>
      apply (M.power_spec _ _).mpr <;> intro v hv <;>
      rcases (M.pair_spec _ _ _).mp hv with rfl|rfl <;> assumption
  apply (M.power_spec _ _).mpr
  intro u hu
  rcases (M.pair_spec _ _ _).mp hu with rfl|rfl
  · exact bd 0 x hx
  · exact bd (S 0) y hy

def Unary (M : Model.{u}) (X : M.obj) :=
  ∀ f, GraphOn M f (unaryDom M X) X → ∃ B z, Full M X B ∧ M.mem z X ∧
    ∀ x, M.mem x B → read M f (t1 M x) ≠ z

def Binary (M : Model.{u}) (X : M.obj) :=
  ∀ f, GraphOn M f (binaryDom M X) X → ∃ B z, Full M X B ∧ M.mem z X ∧
    ∀ x y, M.mem x B → M.mem y B → x ≠ y → read M f (t2 M x y) ≠ z

theorem other (M : Model.{u}) (a : M.obj) : ∃ b, M.mem b (X3 M) ∧ b ≠ a := by
  have eq (n : N M) (y) (h : M.atPair (constant M a) n.v y) : y = a := by
    obtain ⟨i,e⟩ := (constant_spec M a _).mp h
    exact (op_inj (M:=M) e).2
  obtain ⟨z,_,hz,e⟩ := simultaneous_escape M (constant M a)
    (fun i q r h k => (eq i q h).trans (eq i r k).symm)
  refine ⟨_,hz,fun p => e 0 ?_⟩
  rw [p]
  exact (constant_spec M a _).mpr ⟨0,rfl⟩

theorem unary_of_binary (M : Model.{u}) (b : Binary M (X3 M)) : Unary M (X3 M) := by
  intro f hf
  let act (t : M.obj) := read M f (t1 M (read M t M.empty))
  have va : V (base M) act := by unfold act t1 Sets.singleton; fo
  have good (t) (ht : M.mem t (binaryDom M (X3 M))) : M.mem (act t) (X3 M) := by
    obtain ⟨x,y,hx,_,_,rfl⟩ := (binary_spec _ _ _).mp ht
    unfold act
    rw [read_left]
    exact hf.2 _ ((unary_spec _ _ _).mpr ⟨_,hx,rfl⟩)
  obtain ⟨g,hg,eg⟩ := make_graph va good
  obtain ⟨B,z,hB,hz,avoid⟩ := b g hg
  refine ⟨B,z,hB,hz,?_⟩
  intro x hx
  obtain ⟨F,hF⟩ := hB.2
  let a := cls3 M (constant M M.empty)
  obtain ⟨d,hd,ne⟩ := other M a
  have df : read M F d ≠ read M F a := fun e => ne (bij_inj hF hd (basePoint M) e)
  have ex : ∃ y, M.mem y B ∧ x ≠ y := by
    by_cases e : x = read M F a
    · exact ⟨_,(bij_val hF hd).1,fun p => df (p.symm.trans e)⟩
    · exact ⟨_,(bij_val hF (basePoint M)).1,e⟩
  obtain ⟨y,hy,n⟩ := ex
  have e := avoid x y hx hy n
  rw [eg _ ((binary_spec M _ _).mpr ⟨x,y,hB.1 _ hx,hB.1 _ hy,n,rfl⟩)] at e
  unfold act at e
  rw [read_left] at e
  exact e

end IU641.FO
