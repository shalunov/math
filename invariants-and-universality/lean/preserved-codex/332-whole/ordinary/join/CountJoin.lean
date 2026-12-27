import CountDock

namespace InvariantsUniversality.CountArity.Dock.Join
open Set Function
open scoped Classical
noncomputable section

variable {J : Type}

def supp (a : J → Hat → Hat) (w : Cantor) :=
  {r | ∀ j S, w ∈ (a j S).val → r ∈ S.val}

def cell (a : J → Hat → Hat) (j : J) (F : Set Cantor) :=
  {w | supp a w = F ∧ ∃ S, w ∈ (a j S).val}

def Locality (a : J → Hat → Hat) :=
  (∀ j S w, w ∈ (a j S).val → (supp a w).Finite) ∧
  (∀ j S T w, (∀ r ∈ supp a w, r ∈ S.val ↔ r ∈ T.val) →
    w ∈ (a j S).val → w ∈ (a j T).val) ∧
  (∀ j, ¬Flat (a j) → ∀ F, F.Finite → (cell a j F).Infinite)

theorem blocks {a : J → Hat → Hat} (p : Locality a) (j : J) : Blocks (a j) := by
  refine ⟨cell a j,?_,?_,p.2.2 j⟩
  · intro S w
    constructor
    · intro hw
      exact ⟨supp a w,p.1 j S w hw,fun _ h => h j S hw,rfl,S,hw⟩
    · rintro ⟨F,_,sub,eq,T,hw⟩
      exact p.2.1 j T S w (fun r hr => iff_of_true (hr j T hw) (sub (eq ▸ hr))) hw
  · intro F G _ _ ne
    exact disjoint_left.mpr fun _ h k => ne (h.1.symm.trans k.1)

def UnaryProjection := ∀ (J : Type) [Countable J] (h : J → X → Hat),
  (∀ j, ListLift (h j)) → ∃ (e : Hat ↪ X) (g : Row → Row), Measurable g ∧
    (∀ b, read (g b) = (e (allRows b)).val) ∧ Locality (fun j => h j ∘ e)

theorem unary (p : UnaryProjection) : Unary := by
  intro J _ h lifts
  obtain ⟨e,g,m,l,s⟩ := p J h lifts
  have inf (b : Row) : (read (g b)).Infinite := l b ▸ (e (allRows b)).property.2
  exact ⟨e,⟨e.injective,fun b => ⟨g b,inf b⟩,m.subtype_mk,fun b => Subtype.ext (l b)⟩,blocks s⟩

def name (n k : ℕ) : Names :=
  ⟨chainRow n k,by rw [read_chainRow]; exact chain_infinite _ _⟩

def listing (r : Cantor) (m : ℕ) : Names :=
  let n := (Nat.unpair m).1
  name n (min (Nat.unpair m).2 (width r n - 1))

theorem listing_borel : Measurable listing := by
  apply Measurable.of_eval
  intro m
  let n := (Nat.unpair m).1
  let u (b : Bool) := name n (min (Nat.unpair m).2 (2*n+2+(if b then 1 else 0)-1))
  exact (show Measurable u from measurable_of_countable u).comp (measurable_pi_apply n)

variable {B Y : Type} [MeasurableSpace B] {q : B → Y}

theorem realize {R : Y → Y → Prop} {f : Names → B} (hf : Reduction q f)
    (cmp : ∀ a b, R (q (f a)) (q (f b)) ↔ Comp (read a.val) (read b.val)) (r : Cantor) :
    let D := range (q ∘ f ∘ listing r)
    D.Countable ∧ D.Infinite ∧ color R D = r := by
  let a (i : Idx r) := q (f (name i.1 i.2.val))
  have eq : range (q ∘ f ∘ listing r) = range a := by
    ext y
    constructor
    · rintro ⟨m,rfl⟩
      let n := (Nat.unpair m).1
      have pos : 0 < width r n := by unfold width; omega
      exact ⟨⟨n,⟨min (Nat.unpair m).2 (width r n - 1),by omega⟩⟩,rfl⟩
    · rintro ⟨⟨n,k⟩,rfl⟩
      refine ⟨Nat.pair n k.val,?_⟩
      have le : k.val ≤ width r n - 1 := by omega
      simp only [comp_apply,listing,Nat.unpair_pair,min_eq_left le,a]
  dsimp only
  rw [eq]
  obtain ⟨inj,_,edges⟩ := model_spec r
  apply sizes
  · intro i j h
    apply inj
    simpa only [name,read_chainRow,model] using
      (hf.2 (name i.1 i.2.val) (name j.1 j.2.val)).mp h
  · intro i j
    apply (cmp (name i.1 i.2.val) (name j.1 j.2.val)).trans
    simpa only [name,read_chainRow,model] using edges i j

variable {N I : Type} [LinearOrder I] [Countable I] (H : HC Y N I)

theorem countable (wf : WellFounded ((· < ·) : I → I → Prop))
    (reader : H.Reader q) (tests : H.subTests q)
    (thin : ∀ c, Copy q c → Thin (fun i => H.L i ∘ c)) (p : UnaryProjection) :
    Measurable (fun b : ℕ → B => color H.edge (range (q ∘ b))) ∧
    ∀ g, Reduction q g → FullOn (color H.edge) (range (q ∘ g)) ∧
      ∃ f, Reduction q f ∧ range (q ∘ f) ⊆ range (q ∘ g) ∧
        (∀ a b, H.edge (q (f a)) (q (f b)) ↔ Comp (read a.val) (read b.val)) ∧
        Measurable (fun r m => f (listing r m)) ∧
        ∀ r, let D := range (q ∘ f ∘ listing r)
             D ⊆ range (q ∘ f) ∧ D.Countable ∧ D.Infinite ∧ color H.edge D = r := by
  obtain ⟨meas,all⟩ := H.original (H.finish wf reader tests (unary p) thin)
  refine ⟨meas,fun g hg => ?_⟩
  obtain ⟨full,f,hf,sub,cmp⟩ := all g hg
  refine ⟨full,f,hf,sub,cmp,?_,fun r => ⟨?_,realize hf cmp r⟩⟩
  · exact Measurable.of_eval fun m => hf.1.comp ((measurable_pi_apply m).comp listing_borel)
  · rintro _ ⟨m,rfl⟩
    exact ⟨listing r m,rfl⟩

end
end InvariantsUniversality.CountArity.Dock.Join
