import NervePair

/-! Disjoint supports use disjoint sets of bit positions. The joint conclusion
is evaluated on every single internal set of degree vectors at once. -/

open IU823
open IU1082 (real nat)
open ZFSet (pair)
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.MissingMass (join)
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.JPCube (fairHaar)
noncomputable section
namespace IU223
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

variable {M : U} {Z : TransitiveZF M} {α : Type*} {I J : Type} {A : Box Z α}
open scoped Classical
variable {L : ListIndex Z I} {K : ListIndex Z J} {a : Base L} {F : Family L K}
variable {S : J → Finset I}

def extract (Z : TransitiveZF M) (e : ℕ → ℕ) (h : Num (N Z) e) (x : R M) : R M :=
  ⟨fun k => x.val (e k),by
    have t : V (N Z) (fun _ => real (fun k => x.val (e k))) := by
      apply V.real
      have f := h.comp (f:=Prod.snd) (V.snd (N Z) (N Z))
      exact (f.v.mem (V.const x.property)).congr fun _ => IU1082.mem_real _ _
    exact t.memM 0⟩

/-- Remaining general change-of-variables requirement on coded tests. -/
def BitRule (Z : TransitiveZF M) :=
  ∀ (e : ℕ → ℕ) (h : Num (N Z) e), Function.Injective e →
    ∀ p, D (Re Z) p → (Full (fun x => p (extract Z e h x)) ↔ Full p)

def fresh (K : ListIndex Z J) (j : J) (x : R M) : R M :=
  row Z (K.slot j + 1) x

def Independent (a : Base L) (F : Family L K) :=
  ∀ b ∈ M, (Full fun x => (vector a F x).val ∈ b) ↔
    Full fun x => vec K (fun j => out a F j (fresh K j x)) ∈ b

def used (L : ListIndex Z I) (S : J → Finset I) (n : ℕ) (j : J) :=
  ∃ i ∈ S j, L.slot i = n.unpair.1

def tag (L : ListIndex Z I) (K : ListIndex Z J) (S : J → Finset I) (n : ℕ) :=
  if h : ∃ j, used L S n j then K.slot h.choose + 1 else 0

theorem tag_slot (dis : Pairwise (fun j k => Disjoint (S j) (S k))) (K : ListIndex Z J)
    {n : ℕ} {j : J} (u : used L S n j) : tag L K S n = K.slot j + 1 := by
  have h : ∃ k, used L S n k := ⟨j,u⟩
  have e : h.choose = j := by
    by_contra w
    obtain ⟨i,hi,e⟩ := h.choose_spec
    obtain ⟨l,hl,g⟩ := u
    exact Finset.disjoint_left.mp (dis w) hi (L.embed (e.trans g.symm).symm ▸ hl)
  rw [tag,dite_eq_left h,e]

theorem numbered_tag (sup : Supports a F S)
    (dis : Pairwise (fun j k => Disjoint (S j) (S k))) : Num (N Z) (tag L K S) := by
  let B := (N Z).prod (N Z)
  let C := B.prod K.box
  have i := V.snd C L.box
  have j := V.snd B K.box
  have n : Num B Prod.fst := V.fst _ _
  have m := Num.last (N Z)
  have h : D C (fun p => used L S p.1.1 p.2) := by
    have e := sup.internal.comp (B:=C.prod L.box) (r:=fun p => (p.1.2,p.2)) ((j.up _).pairing i)
    have r := (L.numbered.comp (f:=Prod.snd) i).eq ((n.left.up _).up _)
    exact D.some L.box (e.and r)
  have k := K.numbered.comp (f:=Prod.snd) j
  apply Num.of_def
  apply ((D.some K.box (h.and ((m.up _).eq k.succ))).or
    ((D.some K.box h).not.and (m.eq (Num.const 0)))).congr
  rintro ⟨n,t⟩
  change ((∃ j, used L S n j ∧ t = K.slot j + 1) ∨
      (¬ ∃ j, used L S n j) ∧ t = 0) ↔ t = tag L K S n
  constructor
  · rintro (⟨j,u,e⟩|⟨u,e⟩)
    · exact e.trans (tag_slot dis K u).symm
    · rwa [tag,dite_eq_right u]
  · intro e
    by_cases hu : ∃ j, used L S n j
    · obtain ⟨j,u⟩ := hu
      exact .inl ⟨j,u,e.trans (tag_slot dis K u)⟩
    · exact .inr ⟨hu,by rwa [tag,dite_eq_right hu] at e⟩

theorem full_indices (Q : FairRules Z) {p : J × R M → Prop}
    (h : D (K.box.prod (Re Z)) p) (t : ∀ j, Full fun x => p (j,x)) :
    Full fun x => ∀ j, p (j,x) := by
  let B := (N Z).prod (Re Z)
  have num : Num B Prod.fst := V.fst _ _
  have j := V.snd B K.box
  have c := h.comp (B:=B.prod K.box) (r:=fun a => (a.2,a.1.2))
    (j.pairing ((V.snd (N Z) (Re Z)).up _))
  have e := D.each K.box (((K.numbered.comp (f:=Prod.snd) j).eq (num.up _)).imp c)
  apply (Q.sequence e ?_).mono
  · exact fun _ hx k => hx (K.slot k) k rfl
  · intro n
    by_cases h' : ∃ k, K.slot k = n
    · obtain ⟨k,rfl⟩ := h'
      exact (t k).mono fun _ hx i hi => (K.embed hi).symm ▸ hx
    · exact full_of_all Z fun _ i hi => (h' ⟨i,hi⟩).elim

theorem fresh_coded (K : ListIndex Z J) :
    V (K.box.prod (Re Z)) (fun p => real (fresh K p.1 p.2).val) :=
  vrow (x:=fun p : J × R M => p.2.val) (V.snd _ _)
    (K.numbered.comp (f:=Prod.fst) (V.fst _ _)).succ

theorem disjoint_joint (Q : FairRules Z) (maps : BitRule Z) (sup : Supports a F S)
    (dis : Pairwise (fun j k => Disjoint (S j) (S k))) : Independent a F := by
  let e (n : ℕ) := Nat.pair (tag L K S n) n
  have ident : Num (N Z) id := V.self _
  have ne : Num (N Z) e := (numbered_tag sup dis).pair ident
  have inj : Function.Injective e := fun _ _ h => (Nat.pair_eq_pair.mp h).2
  let shuffle := extract Z e ne
  have vs : V (Re Z) (fun x => real (shuffle x).val) := by
    apply V.real
    have f := ne.comp (f:=Prod.snd) (V.snd (Re Z) (N Z))
    exact (f.v.mem (V.fst (Re Z) (N Z))).congr fun _ => IU1082.mem_real _ _
  have each : ∀ j, Full (fun x => out a F j (shuffle x) = out a F j (fresh K j x)) := by
    intro j
    obtain ⟨p,hp,t,w⟩ := sup.factors j
    have h := (maps e ne inj p hp).mpr t
    have f : Num (N Z) (fun n => Nat.pair (K.slot j + 1) n) :=
      (Num.const _).pair ident
    have g := (maps _ f (fun _ _ eq => (Nat.pair_eq_pair.mp eq).2) p hp).mpr t
    apply (h.both Z g).mono
    intro x hx
    apply w (shuffle x) (fresh K j x) hx.1 hx.2
    intro m hm
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hm
    apply Subtype.ext
    funext k
    let n := Nat.pair (L.slot i) k
    have u : used L S n j := ⟨i,hi,by simp [n]⟩
    change x.val (Nat.pair (tag L K S n) n) = x.val (Nat.pair (K.slot j + 1) n)
    rw [tag_slot dis K u]
  have j := V.fst K.box (Re Z)
  have c := (vout a F (x:=fun p : J × R M => shuffle p.2) (j:=Prod.fst)
    (vs.comp (r:=Prod.snd) (V.snd K.box (Re Z))) j).eq
    (vout a F (x:=fun p : J × R M => fresh K p.1 p.2) (j:=Prod.fst) (fresh_coded K) j)
  have h := full_indices (K:=K) Q c each
  intro b hb
  have cv : D (Re Z) (fun x => (vector a F x).val ∈ b) := (vvector a F).mem (V.const hb)
  rw [← maps e ne inj _ cv]
  have ev (x : R M) (hx : ∀ i, out a F i (shuffle x) = out a F i (fresh K i x)) :
      (vector a F (shuffle x)).val = vec K (fun i => out a F i (fresh K i x)) :=
    congrArg (vec K) (funext hx)
  exact ⟨fun t => (h.both Z t).mono fun x hx => (ev x hx.1) ▸ hx.2,
    fun t => (h.both Z t).mono fun x hx => (ev x hx.1).symm ▸ hx.2⟩

theorem pairwise_joint (Q : FairRules Z) (maps : BitRule Z) (sup : Supports a F S)
    (h : Pairwise (PairIndependent a F)) : Independent a F :=
  disjoint_joint Q maps sup fun _ _ hj => independent_disjoint Q sup (h hj)

end IU223
