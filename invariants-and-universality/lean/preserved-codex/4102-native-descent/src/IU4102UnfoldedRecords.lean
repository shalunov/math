import IU4102UnfoldedRankBank
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

/-- Exact marked and ordinary outputs for one input in the original
tower. The first channel is an internal simultaneous rankwise graph;
the second gives each literal root exposure a distinct mark index. -/
structure UnfoldedRecords (w a L C E z f A U D X I F' p : V) : Prop where
  domain : ∀ x, x ∈ U ↔ RankedCode C a x
  root : pair p a f
  layer : DescendantRun w L U z p D
  descendants : ∀ x, x ∈ X ↔ IsDescendant D x
  injection : graph I (el X) (el w) ∧ ∀ p q k, val I p k → val I q k → p = q
  alphabet : fam F' (el a) ∧ ∀ r g, val F' r g ↔ r ∈ a ∧ AlphabetBlock w C X I A r g
  marks : ∀ r n Z, r ∈ a → (RootSignal L C E a z f n r Z ↔
    ∃ g k x, val F' r g ∧ MarkedAlphabetSlot L g I a z f r n k x ∧ RankRead C E r x Z)

theorem actualUnfoldedRecords (H : ZF V)
    {w a L C E Q z f A : V} (hw : omega w) (ad : AD w)
    (ha : ord a) (lad : ladder w a L) (tw : tower w a L C E Q)
    (zw : z ∈ w) (zz : void z) (cf : row C a f)
    (omegaSlots : ∀ i, le i a → lim i → ∀ n, LadderDomain L i n ↔ n ∈ w)
    (hA : fam A (fun r => le r a)) (typeA : ∀ r x, val A r x → row C r x) :
    ∃ U D X I F' p, UnfoldedRecords w a L C E z f A U D X I F' p := by
  obtain ⟨U,hU⟩ := rankedCodeSet H C a
  obtain ⟨p,pf⟩ := pairExists H a f
  have pu := (hU p).mpr ⟨a,f,.inr rfl,cf,pf⟩
  obtain ⟨D,hD⟩ := actualDescendantRun (L := L) H hw zw zz pu
  obtain ⟨X,hX⟩ := descendantSet H hD
  obtain ⟨I,gi,ii⟩ := countableDescendantSet H hw ad lad tw omegaSlots zz pu hU hD hX
  have rank (q r x : V) (qX : q ∈ X) (rx : pair q r x) : row C r x := by
    obtain ⟨n,S,ns,qs⟩ := (hX q).mp qX
    obtain ⟨r',x',_,cx,qx⟩ := (hU q).mp ((typed hD.1 ns).2 q qs)
    obtain ⟨e,e'⟩ := pairInj qx rx
    subst r'; subst x'
    exact cx
  obtain ⟨F',hf,ef⟩ := actualAlphabetBank H hw hA typeA rank ii
  refine ⟨U,D,X,I,F',p,hU,pf,hD,hX,⟨gi,ii⟩,⟨hf,ef⟩,?_⟩
  intro r n W hr
  obtain ⟨g,rg⟩ := total hf hr
  obtain ⟨d,_,_,dg⟩ := ((ef r g).mp rg).2
  refine (exactAlphabetMarks H hw ha lad tw hU cf pf hD hX gi dg).trans ⟨?_,?_⟩
  · rintro ⟨k,x,kg,kx⟩
    exact ⟨g,k,x,rg,kg,kx⟩
  · rintro ⟨g',k,x,rg',kg,kx⟩
    exact ⟨k,x,(unique hf rg' rg) ▸ kg,kx⟩

theorem unfoldedRecordKernel (H : ZF V)
    {w a L C E Q z f g A U D X I F' p D' X' I' G' q : V}
    (hw : omega w) (ha : ord a) (pa : ¬ void a) (lad : ladder w a L) (tw : tower w a L C E Q)
    (zz : void z) (triples : ∀ n y, rel L a n y → TripleRank w a z y)
    (cf : row C a f) (cg : row C a g) (hA : fam A (fun r => le r a))
    (left : UnfoldedRecords w a L C E z f A U D X I F' p)
    (right : UnfoldedRecords w a L C E z g A U D' X' I' G' q) :
    rel E a f g ↔
      (∀ r u v, val F' r u → val G' r v → CodeInclusion E r u v ∧ CodeInclusion E r v u) ∧
      (∀ r n Z, r ∈ a →
        ((∃ t k x, val F' r t ∧ MarkedAlphabetSlot L t I a z f r n k x ∧ RankRead C E r x Z) ↔
         (∃ t k x, val G' r t ∧ MarkedAlphabetSlot L t I' a z g r n k x ∧ RankRead C E r x Z))) := by
  constructor
  · intro fg
    obtain ⟨sim,sim'⟩ := allDescendantsEquivalent H hw ha lad tw zz left.domain
      left.layer right.layer left.descendants right.descendants
      ((left.domain p).mpr ⟨a,f,.inr rfl,cf,left.root⟩) ⟨a,f,g,left.root,right.root,fg⟩
    refine ⟨?_,?_⟩
    · intro r u v fu gv
      obtain ⟨ra,fu'⟩ := (left.alphabet.2 r u).mp fu
      have gv' := ((right.alphabet.2 r v).mp gv).2
      exact ⟨alphabetSlotMatches H hw ha lad tw (.inl ra) hA left.injection.1 right.injection.1 fu' gv' sim,
        alphabetSlotMatches H hw ha lad tw (.inl ra) hA right.injection.1 left.injection.1 gv' fu' sim'⟩
    · intro r n Z ra
      exact (left.marks r n Z ra).symm.trans
        ((((rootSignalsReflect H hw ha pa lad tw zz triples cf cg).mp fg) n r Z).trans (right.marks r n Z ra))
  · intro both
    refine (rootSignalsReflect H hw ha pa lad tw zz triples cf cg).mpr fun n r Z => ⟨?_,?_⟩
    · intro fZ
      obtain ⟨x,rx,_⟩ := rootCodeSourceLabel.mp fZ
      obtain ⟨v,pv⟩ := pairExists H r x
      have ra := (rootCodeSourceDescendant H hw ha lad tw left.domain cf left.root left.layer pv rx).1
      exact (right.marks r n Z ra).mpr ((both.2 r n Z ra).mp ((left.marks r n Z ra).mp fZ))
    · intro gZ
      obtain ⟨x,rx,_⟩ := rootCodeSourceLabel.mp gZ
      obtain ⟨v,pv⟩ := pairExists H r x
      have ra := (rootCodeSourceDescendant H hw ha lad tw right.domain cg right.root right.layer pv rx).1
      exact (left.marks r n Z ra).mpr ((both.2 r n Z ra).mpr ((right.marks r n Z ra).mp gZ))

end IU4102.Native
