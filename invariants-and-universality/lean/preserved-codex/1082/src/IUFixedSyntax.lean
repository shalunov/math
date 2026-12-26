import IUPullback
import IUFragment
import IUFixedMatrix

/-!
# Substitution on ground Borel code trees

Two instances of functional Replacement suffice. The first collects least
partial graphs, both for the children of a countable join and for the
requested set of roots. The second builds the sequence of outputs of a
join. Each equation of a partial graph refers positively to the graph,
so it continues to hold when other valid entries are added.
-/

set_option autoImplicit false
noncomputable section

namespace IU1082.Conventional

open IUActualGroundForcing IUActualGroundForcing.Membership ZFSet

namespace SyntaxSchema

local infix:50 " ∊ₘ " => member
local infix:50 " ≐ₘ " => equal
local infixr:35 " ∧ₘ " => both
local infixr:30 " ∨ₘ " => either
local infixr:25 " ⟹ₘ " => implies

def joinF (w f g v : Tm) : Fm :=
  (Ab v fun e => Eb w fun i => E fun z => e ≐ₘ pack i z) ∧ₘ
  Ab w fun i => E fun t => E fun z =>
    pack i t ∊ₘ g ∧ₘ pack t z ∊ₘ f ∧ₘ pack i z ∊ₘ v ∧ₘ
    A fun u => pack i u ∊ₘ v ⟹ₘ u ≐ₘ z

def stepF (w zero one s f x y : Tm) : Fm :=
  (x ∊ₘ w ∧ₘ pack x y ∊ₘ s) ∨ₘ
  (E fun t => E fun z =>
    x ≐ₘ pack zero t ∧ₘ pack t z ∊ₘ f ∧ₘ y ≐ₘ pack zero z) ∨ₘ
  E fun g => E fun v =>
    x ≐ₘ pack one g ∧ₘ y ≐ₘ pack one v ∧ₘ joinF w f g v

def coversF (w zero one s r f : Tm) : Fm :=
  (Ab f fun e => E fun x => E fun y => e ≐ₘ pack x y ∧ₘ stepF w zero one s f x y) ∧ₘ
  E fun z => pack r z ∊ₘ f

def leastReplacement : Formula :=
  (A fun w => A fun zero => A fun one => A fun s =>
    replaceBy fun r f => coversF w zero one s r f ∧ₘ
      A fun k => coversF w zero one s r k ⟹ₘ Ab f fun e => e ∊ₘ k) 0

def joinReplacement : Formula :=
  (A fun g => A fun f => replaceBy fun i e => E fun t => E fun z =>
    pack i t ∊ₘ g ∧ₘ pack t z ∊ₘ f ∧ₘ e ≐ₘ pack i z) 0

end SyntaxSchema

open SyntaxSchema

def syntaxSentences : List Formula := [leastReplacement, joinReplacement]

theorem syntaxClosed (s : Formula) (hs : s ∈ syntaxSentences) : s.Scoped 0 := by
  simp only [syntaxSentences, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl <;> decide

namespace SyntaxSchema

private def Join (M F g v : ZFSet.{0}) : Prop :=
  (∀ e ∈ v, ∃ i ∈ ZFSet.omega, ∃ z ∈ M, e = pair i z) ∧
  ∀ i ∈ ZFSet.omega, ∃ t ∈ M, ∃ z ∈ M,
    pair i t ∈ g ∧ pair t z ∈ F ∧ pair i z ∈ v ∧ ∀ u ∈ M, pair i u ∈ v → u = z

private def Step (M S F x y : ZFSet.{0}) : Prop :=
  (x ∈ ZFSet.omega ∧ pair x y ∈ S) ∨
  (∃ t ∈ M, ∃ z ∈ M, x = pair (nat 0) t ∧ pair t z ∈ F ∧ y = pair (nat 0) z) ∨
  ∃ g ∈ M, ∃ v ∈ M, x = pair (nat 1) g ∧ y = pair (nat 1) v ∧ Join M F g v

private def Valid (M S F : ZFSet.{0}) : Prop :=
  ∀ e ∈ F, ∃ x ∈ M, ∃ y ∈ M, e = pair x y ∧ Step M S F x y

private def Covers (M S x F : ZFSet.{0}) : Prop :=
  Valid M S F ∧ ∃ y ∈ M, pair x y ∈ F

private def Least (M S x F : ZFSet.{0}) : Prop :=
  Covers M S x F ∧ ∀ K ∈ M, Covers M S x K → ∀ e ∈ F, e ∈ K

private def Cell (M g F i e : ZFSet.{0}) : Prop :=
  ∃ t ∈ M, ∃ z ∈ M, pair i t ∈ g ∧ pair t z ∈ F ∧ e = pair i z

private abbrev rawGraph (s : ℕ → Code) := graph fun i => (s i).raw

variable {M S F K x y g v X : ZFSet.{0}} {s : ℕ → Code}

private theorem index {i : ZFSet.{0}} (hi : i ∈ ZFSet.omega) : ∃ n, nat n = i := by
  rw [omega_eq_nat_range] at hi
  exact ZFSet.mem_range.mp hi

private theorem pair_not_nat (x y : ZFSet.{0}) : pair x y ∉ ZFSet.omega := by
  intro hi
  obtain ⟨n,hn⟩ := index hi
  cases n with
  | zero =>
    have hm : ({x} : ZFSet) ∈ nat 0 := hn.symm ▸ (mem_insert _ _ : ({x} : ZFSet) ∈ pair x y)
    simp [nat] at hm
  | succ n =>
    have hm : (∅ : ZFSet) ∈ nat (n+1) := by
      rw [← Ordinal.toZFSet_zero, nat, Ordinal.toZFSet_mem_toZFSet_iff]
      simp
    rw [hn, ZFSet.pair, mem_insert_iff, mem_singleton] at hm
    rcases hm with eq | eq
    · exact notMem_empty x (eq.symm ▸ mem_singleton.mpr rfl)
    · exact notMem_empty x (eq.symm ▸ mem_insert x {y})

private theorem step_mono (t : Step M S F x y) (sub : F ⊆ K) : Step M S K x y := by
  rcases t with a | ⟨b,hb,z,hz,hx,hf,hy⟩ | ⟨d,hd,u,hu,hx,hy,ht,j⟩
  · exact .inl a
  · exact .inr (.inl ⟨b,hb,z,hz,hx,sub hf,hy⟩)
  · refine .inr (.inr ⟨d,hd,u,hu,hx,hy,ht,?_⟩)
    intro i hi
    obtain ⟨b,hb,z,hz,hg,hf,hv,he⟩ := j i hi
    exact ⟨b,hb,z,hz,hg,sub hf,hv,he⟩

private theorem entry (f : Valid M S F) (h : pair x y ∈ F) :
    x ∈ M ∧ y ∈ M ∧ Step M S F x y := by
  obtain ⟨a,ha,b,hb,e,t⟩ := f _ h
  obtain ⟨rfl,rfl⟩ := pair_inj.mp e
  exact ⟨ha,hb,t⟩

private theorem joined (j : Join M F g v) :
    ∃ u : ℕ → ZFSet.{0}, (∀ n, ∃ t, pair (nat n) t ∈ g ∧ pair t (u n) ∈ F) ∧
      v = graph u := by
  choose t _ u _ hg hf hv hu using fun i => j.2 _ (nat_omega i)
  refine ⟨u,fun n => ⟨t n,hg n,hf n⟩,ZFSet.ext fun e => ?_⟩
  constructor
  · intro he
    obtain ⟨i,hi,z,hz,rfl⟩ := j.1 e he
    obtain ⟨n,rfl⟩ := index hi
    exact (mem_graph u n z).mpr (hu n z hz he).symm
  · intro he
    obtain ⟨i,rfl⟩ := ZFSet.mem_range.mp he
    exact hv i

private theorem recursion (f : Valid M S F) (total : ∀ x ∈ X, ∃ y, pair x y ∈ F) :
    SyntaxRecursion S X F := by
  refine ⟨total,?_,?_,?_⟩
  · intro n y h
    rcases (entry f h).2.2 with a | ⟨t,_,_,_,e,_⟩ | ⟨g,_,_,_,e,_⟩
    · exact a.2
    · exact (pair_not_nat _ _ (e ▸ nat_omega n)).elim
    · exact (pair_not_nat _ _ (e ▸ nat_omega n)).elim
  · intro t y h
    rcases (entry f h).2.2 with a | ⟨b,_,z,_,e,hz,hy⟩ | ⟨g,_,_,_,e,_⟩
    · exact (pair_not_nat _ _ a.1).elim
    · obtain rfl := (pair_inj.mp e).2
      exact ⟨z,hz,hy⟩
    · exact (Nat.zero_ne_one (nat_injective (pair_inj.mp e).1)).elim
  · intro g y h
    rcases (entry f h).2.2 with a | ⟨_,_,_,_,e,_⟩ | ⟨b,_,v,_,e,hy,hv⟩
    · exact (pair_not_nat _ _ a.1).elim
    · exact (Nat.zero_ne_one (nat_injective (pair_inj.mp e).1.symm)).elim
    · obtain rfl := (pair_inj.mp e).2
      obtain ⟨u,hu,rfl⟩ := joined hv
      exact ⟨u,hu,hy⟩

private theorem canonical {c : Code} (f : Covers M (rawGraph s) c.raw F) :
    pair c.raw (c.pullBit s).raw ∈ F := by
  obtain ⟨z,_,hz⟩ := f.2
  have R : SyntaxRecursion (rawGraph s) ∅ F :=
    recursion f.1 fun x hx => (notMem_empty x hx).elim
  rwa [← R.exact c z hz]

variable (P : InternalForcing M) (B : CheckFragment M) (hw : ZFSet.omega ∈ M)

include P in
private theorem right_mem (h : pair x y ∈ M) : y ∈ M :=
  P.down (P.down h (mem_pair.mpr (.inr rfl))) (mem_pair.mpr (.inr rfl))

include P in
private theorem graph_mem {a : ℕ → Code} (h : rawGraph a ∈ M) (n : ℕ) :
    (a n).raw ∈ M :=
  right_mem P (P.down h ((mem_graph _ n _).mpr rfl))

include P B in
private theorem gather (R : CheckFormula.Replace M (Least M S)) (hX : X ∈ M)
    (each : ∀ x ∈ X, ∃ F ∈ M, Least M S x F) :
    ∃ U ∈ M, Valid M S U ∧ (∀ x ∈ X, Covers M S x U) ∧
      ∀ K ∈ M, (∀ x ∈ X, Covers M S x K) → U ⊆ K := by
  obtain ⟨D,hD,spec⟩ := R X hX (by
    intro x hx
    obtain ⟨F,hF,f⟩ := each x hx
    exact ⟨F,hF,f,fun K hK k => ZFSet.ext fun e =>
      ⟨k.2 _ hF f.1 e,f.2 _ hK k.1 e⟩⟩)
  have sub (F) (hf : F ∈ D) : F ⊆ sUnion D :=
    fun _ he => mem_sUnion.mpr ⟨F,hf,he⟩
  have good : Valid M S (sUnion D) := by
    intro e he
    obtain ⟨F,hf,heF⟩ := mem_sUnion.mp he
    obtain ⟨_,_,f⟩ := (spec F (P.down hD hf)).mp hf
    obtain ⟨x,hx,y,hy,eq,t⟩ := f.1.1 _ heF
    exact ⟨x,hx,y,hy,eq,step_mono t (sub F hf)⟩
  refine ⟨_,B.sUnion hD,good,?_,?_⟩
  · intro x hx
    obtain ⟨F,hF,f⟩ := each x hx
    obtain ⟨y,hy,he⟩ := f.1.2
    exact ⟨good,y,hy,sub F ((spec F hF).mpr ⟨x,hx,f⟩) he⟩
  · intro K hK k e he
    obtain ⟨F,hf,heF⟩ := mem_sUnion.mp he
    obtain ⟨x,hx,f⟩ := (spec F (P.down hD hf)).mp hf
    exact f.2 K hK (k x hx) e heF

include B in
private theorem extend_root (c : Code) (hc : c.raw ∈ M) (hy : (c.pullBit s).raw ∈ M)
    (hF : F ∈ M) (f : Valid M (rawGraph s) F)
    (step : Step M (rawGraph s) F c.raw (c.pullBit s).raw)
    (below : ∀ K ∈ M, Covers M (rawGraph s) c.raw K → F ⊆ K) :
    ∃ H ∈ M, Least M (rawGraph s) c.raw H := by
  let H := ({pair c.raw (c.pullBit s).raw} : ZFSet) ∪ F
  have sub : F ⊆ H := fun _ he => mem_union.mpr (.inr he)
  have root : pair c.raw (c.pullBit s).raw ∈ H :=
    mem_union.mpr (.inl (mem_singleton.mpr rfl))
  have good : Valid M (rawGraph s) H := by
    intro e he
    rcases mem_union.mp he with hr | hf
    · exact ⟨_,hc,_,hy,mem_singleton.mp hr,step_mono step sub⟩
    obtain ⟨x,hx,y,hym,eq,t⟩ := f _ hf
    exact ⟨x,hx,y,hym,eq,step_mono t sub⟩
  have D := B.toGroundBase
  refine ⟨H,D.union (D.singleton (D.pair hc hy)) hF,⟨good,_,hy,root⟩,?_⟩
  intro K hK k e he
  rcases mem_union.mp he with hr | hf
  · rw [mem_singleton.mp hr]
    exact canonical k
  · exact below K hK k hf

include P B hw in
private theorem children {a : ℕ → Code} (ha : rawGraph a ∈ M) :
    ∃ D ∈ M, ∀ x, x ∈ D ↔ ∃ i, (a i).raw = x := by
  obtain ⟨D,hD,spec⟩ := B.values _ ha _ hw (by
    intro x hx
    obtain ⟨i,rfl⟩ := index hx
    exact ⟨_,graph_mem P ha i,(mem_graph _ i _).mpr rfl,
      fun y _ hy => ((mem_graph _ i y).mp hy).symm⟩)
  refine ⟨D,hD,fun x => ?_⟩
  constructor
  · intro hx
    obtain ⟨y,hy,he⟩ := (spec _ (P.down hD hx)).mp hx
    obtain ⟨i,rfl⟩ := index hy
    exact ⟨i,(mem_graph _ i _).mp he⟩
  · rintro ⟨i,rfl⟩
    exact (spec _ (graph_mem P ha i)).mpr ⟨_,nat_omega i,(mem_graph _ i _).mpr rfl⟩

include P B hw in
private theorem substitute_join {a : ℕ → Code} (ha : rawGraph a ∈ M)
    (R : CheckFormula.Replace M (Cell M (rawGraph a) F))
    (f : Valid M (rawGraph s) F) (hd : ∀ n, Covers M (rawGraph s) (a n).raw F) :
    rawGraph (fun n => (a n).pullBit s) ∈ M ∧
      Join M F (rawGraph a) (rawGraph fun n => (a n).pullBit s) := by
  let v := fun n => ((a n).pullBit s).raw
  have pairs (n) : pair (a n).raw (v n) ∈ F := canonical (hd n)
  have values (n) : v n ∈ M := (entry f (pairs n)).2.1
  have T : SyntaxRecursion (rawGraph s) ∅ F :=
    recursion f fun x hx => (notMem_empty x hx).elim
  refine ⟨graph_of_replace P B.toGroundBase hw _ v R values ?_,?_,?_⟩
  · intro i z _
    constructor
    · rintro ⟨t,_,w,_,ht,hwf,rfl⟩
      obtain rfl := (mem_graph _ i _).mp ht
      exact congrArg (pair (nat i)) (T.exact (a i) w hwf)
    · exact fun eq => ⟨_,graph_mem P ha i,_,values i,(mem_graph _ i _).mpr rfl,pairs i,eq⟩
  · intro e he
    obtain ⟨i,rfl⟩ := ZFSet.mem_range.mp he
    exact ⟨_,nat_omega i,_,values i,rfl⟩
  · intro j hj
    obtain ⟨i,rfl⟩ := index hj
    exact ⟨_,graph_mem P ha i,_,values i,(mem_graph _ i _).mpr rfl,pairs i,
      (mem_graph v i _).mpr rfl,fun u _ hu => ((mem_graph v i u).mp hu).symm⟩

include P B hw in
private theorem least_for_code (hs : rawGraph s ∈ M)
    (R : CheckFormula.Replace M (Least M (rawGraph s)))
    (J : ∀ g ∈ M, ∀ F ∈ M, CheckFormula.Replace M (Cell M g F))
    (c : Code) (hc : c.raw ∈ M) : ∃ F ∈ M, Least M (rawGraph s) c.raw F := by
  have tag (n : ℕ) : nat n ∈ M := P.down hw (nat_omega n)
  induction c with
  | bit n =>
    have empty : (∅ : ZFSet) ∈ M := by simpa [nat] using tag 0
    exact extend_root B (.bit n) hc (graph_mem P hs n) empty
      (fun e he => (notMem_empty e he).elim)
      (.inl ⟨nat_omega n,(mem_graph _ n _).mpr rfl⟩)
      (fun _ _ _ e he => (notMem_empty e he).elim)
  | neg b ih =>
    have hb : b.raw ∈ M := right_mem P hc
    obtain ⟨F,hF,f⟩ := ih hb
    have hz := canonical f.1
    have hm := (entry f.1.1 hz).2.1
    refine extend_root B (.neg b) hc (B.toGroundBase.pair (tag 0) hm) hF f.1.1
      (.inr (.inl ⟨_,hb,_,hm,rfl,hz,rfl⟩)) ?_
    intro K hK k
    have T : SyntaxRecursion (rawGraph s) ∅ K :=
      recursion k.1 fun x hx => (notMem_empty x hx).elim
    obtain ⟨z,hz,_⟩ := T.neg _ _ (canonical k)
    exact fun e => f.2 K hK ⟨k.1,z,(entry k.1 hz).2.1,hz⟩ e
  | join a ih =>
    have ha : rawGraph a ∈ M := right_mem P hc
    obtain ⟨D,hD,spec⟩ := children P B hw ha
    obtain ⟨F,hF,f,dom,below⟩ := gather P B R hD (by
      intro x hx
      obtain ⟨n,rfl⟩ := (spec x).mp hx
      exact ih n (graph_mem P ha n))
    obtain ⟨hv,j⟩ := substitute_join P B hw ha (J _ ha _ hF) f
      (fun n => dom _ ((spec _).mpr ⟨n,rfl⟩))
    refine extend_root B (.join a) hc (B.toGroundBase.pair (tag 1) hv) hF f
      (.inr (.inr ⟨_,ha,_,hv,rfl,rfl,j⟩)) ?_
    intro K hK k
    have T : SyntaxRecursion (rawGraph s) ∅ K :=
      recursion k.1 fun x hx => (notMem_empty x hx).elim
    obtain ⟨u,hu,_⟩ := T.join _ _ (canonical k)
    apply below K hK
    intro x hx
    obtain ⟨n,rfl⟩ := (spec x).mp hx
    obtain ⟨t,ht,he⟩ := hu n
    obtain rfl := (mem_graph _ n _).mp ht
    exact ⟨k.1,u n,(entry k.1 he).2.1,he⟩

end SyntaxSchema

/-- Simultaneous substitution for every tree in the specified ground set. -/
theorem syntax_of_sentences {M : ZFSet.{0}} (P : InternalForcing M) (hM : ModelsGround M)
    (h : ∀ s ∈ syntaxSentences, s.Realize M []) (hw : ZFSet.omega ∈ M) :
    ∀ s : ℕ → Code, graph (fun i => (s i).raw) ∈ M →
      ∀ X ∈ M, (∀ x ∈ X, ∃ c : Code, c.raw = x) →
        ∃ F ∈ M, SyntaxRecursion (graph fun n => (s n).raw) X F := by
  intro s hs X hX codes
  have ev (a : Formula) (ha : a ∈ syntaxSentences) : a.eval M [] :=
    (realize_iff P (hM.base P) a (syntaxClosed a ha)).mp (h a ha)
  have R : CheckFormula.Replace M (Least M (rawGraph s)) :=
    ev leastReplacement (.head _) _ hw _ (P.down hw (nat_omega 0))
      _ (P.down hw (nat_omega 1)) _ hs
  have J : ∀ g ∈ M, ∀ F ∈ M, CheckFormula.Replace M (Cell M g F) :=
    ev joinReplacement (.tail _ (.head _))
  have B := hM.checkFragment P
  obtain ⟨F,hF,f,dom,_⟩ := gather P B R hX (by
    intro x hx
    obtain ⟨c,rfl⟩ := codes x hx
    exact least_for_code P B hw hs R J c (P.down hX hx))
  refine ⟨F,hF,recursion f ?_⟩
  intro x hx
  obtain ⟨y,_,hy⟩ := (dom x hx).2
  exact ⟨y,hy⟩

end IU1082.Conventional
