import IU821Separation

noncomputable section
namespace IU821Internal
open IUActualGroundForcing IUActualGroundForcing.Membership IU1082 ZFSet
open InvariantsUniversality.JPCube (Cantor fairHaar)
open Context
variable {M : Z}

namespace Context
variable {C : Context M} {f : C.Space → Z} {P : C.Space → Z → Prop}

theorem ball (z : ZFModel M) (hf : C.Reads f)
    (h : C.more.Expresses (fun a => P a.2 a.1.val)) :
    C.Expresses (fun a => ∀ t ∈ f a, P a t) := by
  have q : C.Expresses (fun a => ∀ t ∈ M, t ∈ f a → P a t) :=
    allIn (((C.here).mem hf.lift).imp h)
  obtain ⟨_,_,r⟩ := hf
  exact q.congr (fun a => ⟨fun b t ht => b t (z.down (r a).1 ht) ht,
    fun b t _ ht => b t ht⟩)

theorem bex (z : ZFModel M) (hf : C.Reads f)
    (h : C.more.Expresses (fun a => P a.2 a.1.val)) :
    C.Expresses (fun a => ∃ t ∈ f a, P a t) := by
  have q : C.Expresses (fun a => ∃ t ∈ M, t ∈ f a ∧ P a t) :=
    existsIn (((C.here).mem hf.lift).conj h)
  obtain ⟨_,_,r⟩ := hf
  exact q.congr (fun a => ⟨fun ⟨t,_,h1,h2⟩ => ⟨t,h1,h2⟩,
    fun ⟨t,h1,h2⟩ => ⟨t,z.down (r a).1 h1,h1,h2⟩⟩)

theorem Reads.subset {g : C.Space → Z} (hf : C.Reads f) (hg : C.Reads g)
    (z : ZFModel M) : C.Expresses (fun a => f a ⊆ g a) := by
  apply ball z hf (P := fun a x => x ∈ g a)
  exact C.here.mem hg.lift
end Context

/-- Existence and uniqueness on a specified product. A graph is a subset
of the product, which will be enforced by the ambient relative power. -/
def FunctionOn (a b g : Z) : Prop :=
  ∀ x ∈ a, ∃ y ∈ b, pair x y ∈ g ∧ ∀ w ∈ b, pair x w ∈ g → w = y

theorem expressesFunctionOn (z : ZFModel M) {C : Context M}
    {a b g : C.Space → Z} (ha : C.Reads a) (hb : C.Reads b) (hg : C.Reads g) :
    C.Expresses (fun i => FunctionOn (a i) (b i) (g i)) := by
  unfold FunctionOn
  apply ball z ha
  apply bex z hb.lift
  apply Expresses.conj
  · exact (C.here.lift.opair C.more.here z).mem hg.lift.lift
  · apply ball z hb.lift.lift
    exact ((C.here.lift.lift.opair C.more.more.here z).mem hg.lift.lift.lift).imp
      (C.more.more.here.eq C.more.here.lift)

def graphs (M a b : Z) : Z := ZFSet.sep (FunctionOn a b) (ipow M (prod a b))

theorem ZFModel.graphs_mem (z : ZFModel M) {a b : Z} (ha : a ∈ M) (hb : b ∈ M) :
    graphs M a b ∈ M := by
  apply z.separate (z.ipow_mem (z.ground.prod ha hb)) [a,b]
  · simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro x (rfl|rfl) <;> assumption
  · exact expressesFunctionOn z
      (param (v:=[a,b]) ha 0 (by simp) rfl).lift
      (param (v:=[a,b]) hb 1 (by simp) rfl).lift (here _)

def plays (M : Z) := graphs M numbers numbers

theorem ZFModel.plays_mem (z : ZFModel M) : plays M ∈ M :=
  z.graphs_mem z.infinity z.infinity

theorem playCode_mem {p : ℕ → ℕ} (hp : playIn M p) : playCode p ∈ plays M := by
  unfold plays graphs
  refine mem_sep.mpr ⟨mem_ipow.mpr ⟨?_,hp⟩,?_⟩
  · intro e he
    obtain ⟨n,rfl⟩ := mem_range.mp he
    exact pair_mem_prod.mpr ⟨nat_mem_numbers n,nat_mem_numbers (p n)⟩
  · intro x hx
    obtain ⟨n,rfl⟩ := mem_range.mp hx
    exact ⟨nat (p n),nat_mem_numbers _,(mem_graph _ n _).mpr rfl,fun w _ hw =>
      ((mem_graph (fun k => nat (p k)) n w).mp hw).symm⟩

theorem mem_plays {g : Z} : g ∈ plays M ↔ ∃ p, playIn M p ∧ g = playCode p := by
  constructor
  · intro hg
    unfold plays graphs at hg
    obtain ⟨h,f⟩ := mem_sep.mp hg
    obtain ⟨sub,hm⟩ := mem_ipow.mp h
    have digits (n : ℕ) : ∃ i, pair (nat n) (nat i) ∈ g := by
      obtain ⟨y,hy,e,_⟩ := f _ (nat_mem_numbers n)
      obtain ⟨i,rfl⟩ := mem_range.mp hy
      exact ⟨i,e⟩
    choose p hp using digits
    have eq : g = playCode p := by
      refine ZFSet.ext fun u => ?_
      constructor
      · intro hu
        obtain ⟨x,hx,y,hy,rfl⟩ := mem_prod.mp (sub hu)
        obtain ⟨n,rfl⟩ := mem_range.mp hx
        obtain ⟨b,_,_,unique⟩ := f _ (nat_mem_numbers n)
        exact (mem_graph _ n _).mpr ((unique _ (nat_mem_numbers _) (hp n)).trans
          (unique _ hy hu).symm)
      · intro hu
        obtain ⟨n,rfl⟩ := mem_range.mp hu
        exact hp n
    exact ⟨p,by rw [eq] at hm; exact hm,eq⟩
  · rintro ⟨p,hp,rfl⟩
    exact playCode_mem hp

def Determined (M : Z) (P : (ℕ → ℕ) → Prop) : Prop :=
  ∃ i : Bool, ∃ s : List ℕ → ℕ, strategyCode s ∈ M ∧
    ∀ p, playIn M p → follows s i p → (P p ↔ i = false)

/-- Every payoff expressed by a membership formula with internal parameters
gives an actual element of the model to which its AD applies. -/
theorem AD.forFormula (d : AD M) (z : ZFModel M)
    (v : List Z) (hv : ∀ x ∈ v, x ∈ M) (Q : Z → Prop)
    (hQ : (root M v).more.Expresses (fun i => Q i.1.val))
    (P : (ℕ → ℕ) → Prop) (e : ∀ p, playIn M p → (Q (playCode p) ↔ P p)) :
    Determined M P := by
  have hm := z.separate z.plays_mem v hv Q hQ
  obtain ⟨i,s,hs,win⟩ := d _ hm (fun x hx => by
    obtain ⟨p,_,eq⟩ := mem_plays.mp (mem_sep.mp hx).1
    exact ⟨p,eq⟩)
  refine ⟨i,s,hs,fun p hp h => ?_⟩
  have r := win p hp h
  rwa [mem_sep,and_iff_right (playCode_mem hp),e p hp] at r

/-- Constant real sequences are genuine internal plays. -/
theorem ZFModel.constant (z : ZFModel M) (c : ℕ) : playIn M (fun _ => c) := by
  have e : playCode (fun _ => c) = prod numbers {nat c} := by
    refine ZFSet.ext fun x => ?_
    rw [mem_prod,playCode,graph,mem_range]
    constructor
    · rintro ⟨n,rfl⟩
      exact ⟨_,nat_mem_numbers n,_,mem_singleton.mpr rfl,rfl⟩
    · rintro ⟨x,hx,y,hy,rfl⟩
      obtain rfl := mem_singleton.mp hy
      obtain ⟨n,rfl⟩ := mem_range.mp hx
      exact ⟨n,rfl⟩
  unfold playIn
  rw [e]
  exact z.ground.prod z.infinity (z.ground.singleton (z.nat_mem c))

end IU821Internal
