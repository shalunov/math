import IU845Separation
namespace IU845
universe u
variable {M : Type u} [L.Structure M] {a b c d p q f x y : M}
variable {D₀ R : M → Prop}

macro "by_formula" : tactic => `(tactic|
  repeat' first
    | assumption
    | apply dAt
    | apply dOP
    | apply dMem
    | apply dEq
    | apply dAnd
    | apply dOr
    | apply dNot
    | apply dImp
    | apply dIff
    | apply dEx
    | apply dAll
    | apply atomParam
    | apply atomVar
    | apply atomLift)

theorem ZF.same (Z : ZF M) (h : Sub a b) (k : Sub b a) : a = b :=
  Z.ext a b fun i => ⟨h i, k i⟩
theorem ZF.emptyEq (Z : ZF M) (h : EmptySet a) (k : EmptySet b) : a = b :=
  Z.ext a b fun i => ⟨fun h' => (h i h').elim, fun k' => (k i k').elim⟩
theorem ZF.hasDiff (Z : ZF M) (a b : M) : ∃ d, Diff a b d := by
  apply Z.sep a (fun i => ¬ i ∈ₘ b)
  change D (fun v : Fin 1 → M => ¬ v 0 ∈ₘ b)
  by_formula
theorem ZF.hasInter (Z : ZF M) (a b : M) : ∃ d, Intersection a b d := by
  apply Z.sep a (fun i => i ∈ₘ b)
  change D (fun v : Fin 1 → M => v 0 ∈ₘ b)
  by_formula

theorem ZF.hasOP (Z : ZF M) (x y : M) : ∃ p, OP x y p := by
  obtain ⟨s, hs⟩ := Z.pair x x
  obtain ⟨t, ht⟩ := Z.pair x y
  obtain ⟨r, hr⟩ := Z.pair s t
  exact ⟨r, s, t, hs, ht, hr⟩

theorem ZF.uniqueOP (Z : ZF M) (h : OP x y p) (k : OP x y q) : p = q := by
  obtain ⟨s,t,hs,ht,hp⟩ := h
  obtain ⟨s',t',hs',ht',hq⟩ := k
  have es := Z.ext s s' (fun i => (hs i).trans (hs' i).symm)
  have et := Z.ext t t' (fun i => (ht i).trans (ht' i).symm)
  subst s' t'
  exact Z.ext p q fun i => (hp i).trans (hq i).symm

private theorem opFirst (h : OP a b p) (k : OP c d p) : a = c := by
  obtain ⟨s,t,hs,ht,hp⟩ := h
  obtain ⟨s',t',hs',_,hp'⟩ := k
  have hv : a ∈ₘ s' := by
    rcases (hp s').mp ((hp' s').mpr (.inl rfl)) with e|e
    · exact e.symm ▸ (hs a).mpr (.inl rfl)
    · exact e.symm ▸ (ht a).mpr (.inl rfl)
  exact ((hs' a).mp hv).elim id id

private theorem opRightMem (h : OP a b p) (k : OP a d p) : b = a ∨ b = d := by
  obtain ⟨s,t,_,ht,hp⟩ := h
  obtain ⟨s',t',hs',ht',hp'⟩ := k
  have hb := (ht b).mpr (.inr rfl)
  rcases (hp' t).mp ((hp t).mpr (.inr rfl)) with e|e
  · exact .inl (((hs' b).mp (e ▸ hb)).elim id id)
  · exact (ht' b).mp (e ▸ hb)

theorem opInj (h : OP a b p) (k : OP c d p) : a = c ∧ b = d := by
  have e := opFirst h k
  subst c
  refine ⟨rfl, ?_⟩
  rcases opRightMem h k with hb|hb
  · exact (opRightMem k h).elim (fun hd => hb.trans hd.symm) Eq.symm
  · exact hb

theorem Graph.pair (h : Graph f D₀ R) (e : At f x y) : D₀ x ∧ R y := by
  obtain ⟨p,hp,op⟩ := e
  obtain ⟨a,b,ha,hb,op'⟩ := h.1 p hp
  obtain ⟨rfl,rfl⟩ := opInj op op'
  exact ⟨ha,hb⟩
theorem Graph.get (h : Graph f D₀ R) (hx : D₀ x) : ∃ y, At f x y := (h.2 x hx).exists
theorem Graph.uniq (h : Graph f D₀ R) (e : At f x y) (e' : At f x b) : y = b :=
  (h.2 x (h.pair e).1).unique e e'

theorem ZF.formGraph (Z : ZF M) (a : M) (P : M → M → Prop) (R : M → Prop)
    (defi : D (fun v : Fin 2 → M => P (v 0) (v 1)))
    (total : ∀ x, x ∈ₘ a → ∃! y, P x y) (into : ∀ x, x ∈ₘ a → ∀ y, P x y → R y) :
    ∃ f, Graph f (fun x => x ∈ₘ a) R ∧ ∀ x, x ∈ₘ a → ∀ y, At f x y ↔ P x y := by
  let Q (x p : M) := ∃ y, P x y ∧ OP x y p
  have dq : (Set.univ : Set M).Definable₂ L {t | Q t.1 t.2} := by
    change D (fun v : Fin 2 → M => ∃ y, P (v 0) y ∧ OP (v 0) y (v 1))
    apply dEx
    apply dAnd
    · exact Set.Definable.preimage_comp (![Sum.inl 0, Sum.inr 0] : Fin 2 → Fin 2 ⊕ Fin 1) defi
    · by_formula
  have uniq (x : M) (hx : x ∈ₘ a) : ∃! p, Q x p := by
    obtain ⟨y,hy,he⟩ := total x hx
    obtain ⟨p,hp⟩ := Z.hasOP x y
    refine ⟨p, ⟨y,hy,hp⟩, ?_⟩
    rintro q ⟨v,hv,hq⟩
    rw [he v hv] at hq
    exact Z.uniqueOP hq hp
  obtain ⟨f,hf⟩ := Z.repl a Q dq uniq
  have atf (x : M) (hx : x ∈ₘ a) (y : M) : At f x y ↔ P x y := by
    constructor
    · rintro ⟨p,hp,hxy⟩
      obtain ⟨b,_,c,hbc,hop⟩ := (hf p).mp hp
      obtain ⟨rfl,rfl⟩ := opInj hxy hop
      exact hbc
    · intro hy
      obtain ⟨p,hp⟩ := Z.hasOP x y
      exact ⟨p,(hf p).mpr ⟨x,hx,y,hy,hp⟩,hp⟩
  refine ⟨f, ⟨?_, ?_⟩, atf⟩
  · intro p hp
    obtain ⟨x,hx,y,hy,hxy⟩ := (hf p).mp hp
    exact ⟨x,y,hx,into x hx y hy,hxy⟩
  · intro x hx
    exact (existsUnique_congr (atf x hx)).mpr (total x hx)

end IU845
