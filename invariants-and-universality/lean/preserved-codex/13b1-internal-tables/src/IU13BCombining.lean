import IU13BSync

/-! A first generic supplies one assignment deciding any prescribed finite
collection of old inputs. All commitments use that same assignment. -/
noncomputable section
namespace IU13B.Factor
open IU13B.Arith IU13B.First.Ground IUActualGroundForcing ZFSet
open IU13B.Internal IU13B.Tables
variable {M : Z} {P : InternalForcing M}

variable {K : Set P.Conditions} {F : C → C}

def Align (P : InternalForcing M) (K : Set P.Conditions) (F : C → C) :=
  ∀ x y : C, pair (tape x) (tape y) ∈ sUnion (filterSet P K) ↔ tape x ∈ M ∧ F x = y

def Carries (P : InternalForcing M) (K : Set P.Conditions) (a : Assignment) :=
  ∃ h : graph a ∈ P.carrier, (⟨graph a,h⟩ : P.Conditions) ∈ K

theorem Align.value (u : Align P K F) {a : Assignment} (k : Carries P K a)
    {x y} (h : a.val x = some y) : tape x ∈ M ∧ F x = y := by
  obtain ⟨ha,ka⟩ := k
  exact (u x y).mp (mem_sUnion.mpr ⟨graph a,(mem_filterSet P K ⟨_,ha⟩).mpr ka,
    mem_graph.mpr h⟩)

theorem Align.agree (u : Align P K F) {p : R} (k : Carries P K p.a) :
    ∀ x ∈ p.b.H, F x = p.a.total x :=
  fun _ h => (u.value k (p.data h)).2

theorem extract (A : Assigned P) {p : P.Conditions} (h : p ∈ K) :
    ∃ a, Carries P K a ∧ graph a = p.val := by
  obtain ⟨a,e⟩ := ((A.carrier _).mp p.property).2.2
  have ha : graph a ∈ P.carrier := e.symm ▸ p.property
  exact ⟨a,⟨ha,by rw [show (⟨_,ha⟩ : P.Conditions) = p from Subtype.ext e]; exact h⟩,e⟩

theorem combine (A : Assigned P) (hg : Generic P K)
    {a b : Assignment} (h : Carries P K a) (k : Carries P K b) :
    ∃ c, Carries P K c ∧ c.Ext a ∧ c.Ext b := by
  obtain ⟨_,l⟩ := h
  obtain ⟨_,r⟩ := k
  obtain ⟨p,hp,s,t⟩ := hg.directed l r
  obtain ⟨c,hc,e⟩ := extract A hp
  exact ⟨_,hc,graph_ext.mp (by rw [e]; exact (A.order _ _).mp s),
    graph_ext.mp (by rw [e]; exact (A.order _ _).mp t)⟩

theorem cover_inputs (A : Assigned P) (hg : Generic P K) (u : Align P K F)
    {H : Finset C} (l : ∀ x ∈ H, tape x ∈ M) :
    ∃ a, Carries P K a ∧ ∀ x ∈ H, a.val x = some (F x) := by
  classical
  induction H using Finset.induction_on with
  | empty =>
    obtain ⟨_,k⟩ := hg.nonempty
    obtain ⟨a,h,_⟩ := extract A k
    exact ⟨a,h,by simp⟩
  | @insert x H _ ih =>
    obtain ⟨a,ha,h⟩ := ih (fun _ k => l _ (Finset.mem_insert_of_mem k))
    obtain ⟨z,k,e⟩ := mem_sUnion.mp ((u x _).mpr ⟨l _ (Finset.mem_insert_self _ _),rfl⟩)
    obtain ⟨p,rfl⟩ := mem_range.mp k
    obtain ⟨b,hb,r⟩ := extract A p.property
    rw [← r] at e
    obtain ⟨c,hc,s,t⟩ := combine A hg ha hb
    refine ⟨_,hc,fun y hy => ?_⟩
    rcases Finset.mem_insert.mp hy with rfl|m
    · exact t _ _ (mem_graph.mp e)
    · exact s _ _ (h _ m)

theorem stronger {a b : Assignment} (v : a.Ext b) {x} (h : b.val x ≠ none) :
    a.val x ≠ none := by
  cases e : b.val x with
  | none => exact (h e).elim
  | some y => rw [v _ _ e]; simp

end IU13B.Factor
