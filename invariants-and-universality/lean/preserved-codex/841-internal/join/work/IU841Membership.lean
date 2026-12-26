import ICStatement
import IU822ZF
import IU822Games
import IU822Probability
import IU841Selection

/-! Transport along the unique membership symbol. The model's carrier,
omega, and all its quantified elements stay fixed. -/
open FirstOrder FirstOrder.Language
namespace IU841.Link
universe u

def symbol : IU842.L →ᴸ Language.graph where
  onFunction := fun {_} f => Empty.elim f
  onRelation := fun {n} p => by
    obtain ⟨hp⟩ := p
    subst n
    exact adj

variable {M : Type u} [Language.graph.Structure M]
scoped instance as842 : IU842.L.Structure M := symbol.reduct M
scoped instance as822 : IU822Internal.L.Structure M := symbol.reduct M
scoped instance agrees : symbol.IsExpansionOn M where
  map_onFunction := fun _ _ => rfl
  map_onRelation := fun _ _ => rfl

theorem eDef (x y : M) : IU842.e x y ↔ E x y := Iff.rfl
theorem memDef (x y : M) : IU822Internal.mem x y ↔ E x y := by
  have h : (fun i : Fin 2 => if i = 0 then x else y) = ![x,y] := by
    funext i
    refine Fin.cases rfl (fun j => ?_) i
    obtain rfl := Subsingleton.elim j (0 : Fin 1)
    rfl
  unfold IU822Internal.mem
  rw [h]
  rfl

variable {d : Data M} {K : M}
theorem formulaDef {α β : Type} (φ : IU842.L.Formula α)
    (f : α → ↥(Set.univ : Set M) ⊕ β) :
    Form.P (fun v : β → M => φ.Realize (Sum.elim Subtype.val v ∘ f)) := by
  apply Set.definable_iff_exists_formula_sum.mpr
  refine ⟨(symbol.onFormula φ).relabel f, Set.ext fun v => ?_⟩
  simp only [Set.mem_ofPred_eq, Formula.realize_relabel, symbol.realize_onFormula]

theorem scheme {n : ℕ} (φ : IU842.L.Formula (Fin (n+2))) (p : Fin n → M)
    {β : Type} (i j : β) :
    Form.P (fun v : β → M => φ.Realize (Fin.cons (v i) (Fin.cons (v j) p))) := by
  let f : Fin (n+2) → ↥(Set.univ : Set M) ⊕ β :=
    Fin.cons (.inr i) (Fin.cons (.inr j) (fun k : Fin n => .inl ⟨p k,Set.mem_univ _⟩))
  have he : ∀ v : β → M, Sum.elim Subtype.val v ∘ f =
      Fin.cons (v i) (Fin.cons (v j) p) := by
    intro v
    funext k
    refine Fin.cases rfl (fun l => ?_) k
    refine Fin.cases rfl (fun _ => rfl) l
  simpa only [he] using formulaDef φ f

theorem zf842 (h : d.ZF) : IU842.ZF d.z d.w := by
  refine ⟨fun x hx => (h.empty x).mp hx,
    ⟨h.inductiveNat.1,?_⟩,?_,?_,h.pairing,h.union,h.power,?_,?_⟩
  · intro x hx
    obtain ⟨y,sy,hy⟩ := h.inductiveNat.2 x hx
    exact ⟨y,hy,sy⟩
  · rintro a ⟨hz,ha⟩
    apply h.leastNat
    exact ⟨hz,fun x hx => by
      obtain ⟨y,hy,sy⟩ := ha x hx
      exact ⟨y,sy,hy⟩⟩
  · intro a b hab hba
    exact h.ext a b (fun x => ⟨hab x,hba x⟩)
  · intro a hn
    apply h.foundation
    by_contra he
    exact hn (h.ext _ _ fun x =>
      ⟨fun hx => (he ⟨x,hx⟩).elim,fun hx => ((h.empty _).mp hx).elim⟩)
  · intro n φ p a
    exact ⟨h.separation {x | φ.Realize (Fin.cons x (Fin.cons x p))}
        (scheme φ p (0 : Fin 1) 0) a,
      h.replacement {xy | φ.Realize (Fin.cons xy.1 (Fin.cons xy.2 p))}
        (scheme φ p (0 : Fin 2) 1) a⟩

theorem fn842 {X Y : M → Prop} {g : M} :
    IU842.fn g X Y ↔ fn X Y g := by
  constructor
  · rintro ⟨hr,h⟩
    refine ⟨hr,fun x hx => ?_⟩
    obtain ⟨v,hv,hu⟩ := h x hx
    exact ⟨v,⟨(apTyped hr hv).2,hv⟩,fun _ hw => hu _ hw.2⟩
  · rintro ⟨hr,h⟩
    refine ⟨hr,fun x hx => ?_⟩
    obtain ⟨v,hv,hu⟩ := h x hx
    exact ⟨v,hv.2,fun _ hw => hu _ ⟨(apTyped hr hw).2,hw⟩⟩

theorem onto842 (h : d.Inputs K) : IU842.ontoCount d.w d.Y d.q := by
  intro y hy
  obtain ⟨o,f,hf,hi⟩ := h.fibers y hy
  exact ⟨o,f,fn842.mpr hf,hi⟩

theorem app822 (f x y : M) : IU822Internal.app f x y ↔ ap f x y := by
  unfold IU822Internal.app IU822Internal.orderedPair IU822Internal.pairSet
  simp only [memDef]
  exact exists_congr fun _ => and_comm

theorem graph822 (a b f : M) : IU822Internal.graph f a b ↔ fn (el a) (el b) f := by
  rw [← fn842]
  unfold IU822Internal.graph IU822Internal.orderedPair IU822Internal.pairSet
  simp only [memDef,app822]
  rfl

/-- The precise §8.4.4 dock. No implementation or dummy instance is installed. -/
def PositivePart (d : Data M) (L : M) :=
  ∀ τ, d.prob d.Y τ → d.noHit L τ →
    ∃ σ, d.represented σ ∧ below σ τ ∧ d.positive σ

end IU841.Link
