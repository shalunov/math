import IU846NamedLaws

/-! §8.4.6. One internal test, chosen before both probability graphs,
the represented input, the two free weights, or any competitor. The
component codes are constructed on the same membership structure. -/
open FirstOrder FirstOrder.Language IU841 IU841.Link
open IU846.Weight
namespace IU846
universe u
variable {M : Type u} [Language.graph.Structure M] {d : Data M}

/-- The two raw tests actually covered by the common test. The first
has the finite-capital crossing semantics, and the second gives the
literal Borel comeager G-delta for each tape. -/
def witnesses (d : Data M) (h : d.ZF) (L U : M) :=
  ∃ T V, d.test L T ∧ d.test L V ∧ d.covers U T ∧ d.covers U V ∧
    (∀ x, E x d.C → oracleRow d T x) ∧
    (∀ x, E x d.C → ∃ B, d.bor B ∧ IU822Internal.comeager B ∧
      spec B (fun t => E t d.C ∧ ∀ i a, ap V i a → i ≠ d.z → Data.rect a x t)) ∧
    ∀ K, ∀ k : d.Inputs K, ∃ m, Coupled d (IU842.allY d.C) L m ∧
      IU842.law d.z d.w (IU842.allY d.C) m ∧ ∀ (N : NatI h) a,
        ap T N.val a → ∀ t x, E x d.C →
          (Data.rect a x t ↔ Machine.capitalCross k m t x N)

def conclusion846 (d : Data M) (z : d.ZF) :=
  ∃ L U, d.fair L ∧ d.test L U ∧ witnesses d z L U ∧
    (∃! P, MartinLaw d P) ∧ (∃! Q, BaireLaw d Q) ∧
    (∃ N, d.prob d.Y N ∧ d.represented N) ∧
    (∀ u v, d.num u → d.num v → ∃! s, d.plus u v s) ∧
    ∀ P Q, MartinLaw d P → BaireLaw d Q → evaluation d L U P Q

theorem theorem846 (space : DegreeSpace d) : conclusion846 d space.zf := by
  have s := space.setting
  obtain ⟨K,h⟩ := s.inputs
  obtain ⟨L,hl⟩ := fair h
  obtain ⟨T,tt,ot,cap⟩ := Machine.capitalDetector h hl
  obtain ⟨V,tv,cv⟩ := Dense.categoryTest h hl
  obtain ⟨U,tu,cu,vu,reflect⟩ := jointReflection h hl space.quotient tt tv
  have both (x : M) (xc : E x d.C) : rawSuccess d T V x := ⟨ot x xc,cv x xc⟩
  obtain ⟨martin,baire⟩ := namedLaws s space.quotient
  refine ⟨L,U,hl,tu,⟨T,V,tt,tv,cu,vu,ot,fun _ xc => Dense.borelRow h tv (cv _ xc),
    ?_⟩,martin,baire,representedExists s,fun _ _ => sumExists h,?_⟩
  · intro R k
    obtain ⟨m,c,l,e⟩ := cap
    refine ⟨m,c,l,?_⟩
    intro N a na t x xc
    exact e N a na t x xc
  intro P Q mp bq
  obtain ⟨hit,ev⟩ := reflect P Q mp bq
  refine ⟨fun x xc => hit _ xc (both _ xc),?_⟩
  intro N pn rep u v a uv bound
  refine ⟨complement h uv.2.2.1 bound,?_⟩
  intro w wa
  obtain ⟨D,W,X,Y,S,aff,mw,_,_,parts,ww⟩ := construct h pn mp.1 bq.1 uv wa
  have unique := fun R (ar : affine d N P Q w u v R) => affineUnique h pn mp.1 bq.1 ar aff
  refine ⟨⟨D,aff,unique⟩,?_⟩
  intro R ar
  obtain rfl := unique R ar
  obtain ⟨ae,go⟩ := ev N pn rep _ _ _ _ _ _ _ ar.1 parts
  obtain ⟨m,e,sum,res⟩ := go both
  obtain rfl := plusUnique h uv sum
  obtain rfl := apUnique mw.1.1 ww res.2.1
  exact ⟨W,mw,res.1,ww,res.2.2.2.1,res,ae.mono (fun x xc f => f (both x xc))⟩

/-- The given degree-space hypotheses can themselves be realized in
each ambient ZF + AD structure with its specified finite ordinals. -/
theorem canonical846 (z : d.ZF) (ad : d.AD) :
    ∃ C Y q O I, ∃ s : DegreeSpace ({ d with C := C, Y := Y, q := q, O := O, I := I }),
      conclusion846 _ s.zf := by
  obtain ⟨C,Y,q,O,I,s⟩ := canonical z ad
  exact ⟨C,Y,q,O,I,s,theorem846 s⟩

end IU846
