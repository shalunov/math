import IU846Closed

/-! A neighborhood is given by an ordinal of the model. Intersecting a
model-finite family of them requires internal induction, including when the
length is externally nonstandard. -/
open FirstOrder FirstOrder.Language IU841 IU841.Link
open IU822Internal.DiagProb
open IU842 (D Coord)
namespace IU846.Machine
universe u
variable {M : Type u} [Language.graph.Structure M] {d : Data M}
  {K i j n t e f x y : M} {P Q : M → Prop}

def near (d : Data M) (t : M) (P : M → Prop) :=
  ∃ n, d.N n ∧ ∀ u, E u d.C → agrees u t n → P u

theorem near.mono (p : near d t P) (f : ∀ u, E u d.C → P u → Q u) :
    near d t Q := by
  obtain ⟨n,b,go⟩ := p
  exact ⟨n,b,fun u c a => f u c (go u c a)⟩

theorem near.top (z : d.ZF) (f : ∀ u, E u d.C → P u) : near d t P :=
  ⟨d.z,z.inductiveNat.1,fun u c _ => f u c⟩

theorem near.both (z : d.ZF) (p : near d t P) (q : near d t Q) :
    near d t (fun u => P u ∧ Q u) := by
  obtain ⟨n,nn,np⟩ := p
  obtain ⟨m,nm,mq⟩ := q
  rcases (zf842 z).tri nn nm with a|rfl|b
  · refine ⟨m,nm,fun u c h => ⟨np u c (agrees_shorten h ?_),mq u c h⟩⟩
    exact fun i e => (memDef _ _).mpr ((zf842 z).transNat nm _ a i ((memDef _ _).mp e))
  · exact ⟨n,nn,fun u c h => ⟨np u c h,mq u c h⟩⟩
  · refine ⟨n,nn,fun u c h => ⟨np u c h,mq u c (agrees_shorten h ?_)⟩⟩
    exact fun i e => (memDef _ _).mpr ((zf842 z).transNat nn _ b i ((memDef _ _).mp e))

def internal₂ (R : M → M → Prop) :=
  ∀ {α : Type} {a b : (α → M) → M}, Coord a → Coord b → D (fun v => R (a v) (b v))

theorem near.all (z : d.ZF) (nn : d.N n) (R : M → M → Prop) (r : internal₂ R)
    (p : ∀ i, E i n → near d t (R i)) : near d t (fun u => ∀ i, E i n → R i u) := by
  have : Nonempty M := ⟨d.z⟩
  let F (k : M) := near d t (fun u => ∀ i, E i k → E i n → R i u)
  have hd : IU842.D₁ F := by
    tfm
    exact r (Coord.arg _) (Coord.arg _)
  have all : ∀ k, d.N k → F k := by
    apply (zf842 z).induct _ hd
    · exact near.top z (fun _ _ _ e => ((z.empty _).mp e).elim)
    intro i j _ ij prev
    have ni : near d t (fun u => E i n → R i u) := by
      by_cases h : E i n
      · exact (p i h).mono fun _ _ a _ => a
      · exact near.top z fun _ _ e => (h e).elim
    apply (near.both z prev ni).mono
    intro u _ b x xj xn
    rcases (ij x).mp xj with xi|rfl
    · exact b.1 x xi xn
    · exact b.2 xn
  exact (all n nn).mono fun _ _ b i a => b i a a

def safe (z : d.ZF) (e x y u : M) :=
  ∀ f, traced z u e f → ∀ v, IU822Internal.app f x v → y = v

def stable (z : d.ZF) (t e f : M) :=
  IU822Internal.Oracle.partialGraph f ∧
  ∀ x y, IU822Internal.app f x y → near d t (safe z e x y)

theorem safeForm {α : Type} (z : d.ZF) {e x y u : (α → M) → M}
    (ce : Coord e) (cx : Coord x) (cy : Coord y) (cu : Coord u) :
    D (fun v => safe z (e v) (x v) (y v) (u v)) := by
  have : Nonempty M := ⟨d.z⟩
  tfm <;> first | (cases ce <;> solveCoords) | (cases cx <;> solveCoords) |
    (cases cy <;> solveCoords) | (cases cu <;> solveCoords)

theorem stableForm {α : Type} (z : d.ZF) {t e f : (α → M) → M}
    (ct : Coord t) (ce : Coord e) (cf : Coord f) :
    D (fun v => stable z (t v) (e v) (f v)) := by
  have : Nonempty M := ⟨d.z⟩
  tfm <;> first | assumption | (cases ct <;> solveCoords) |
    (cases ce <;> solveCoords) | (cases cf <;> solveCoords)

end IU846.Machine
