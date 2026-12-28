import IU4102AllHeightAgreement
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]
variable {w a L W X O R B E I z o N θ F₀ t T S p u v J k p₀ p₁ C Q P A G K M F' Y q e : V}
variable {D U S' g p₄ p₅ x y r : V}

/-- Read the original first tape and splice it with the original second
tape at the indicated rank. Both resulting diagrams pass U. -/
def SpliceVector (w I z o N p u v t F₀ J U k r : V) : Prop :=
  ∃ S x y b A B, (∀ j, j ∈ S ↔ j ∈ w ∧ HeadMask w I z o N k j) ∧
    val u r x ∧ val v r y ∧ FixedHead w x S y b ∧ val p x A ∧ val p b B ∧
    Passes w U A ∧ Passes w U B ∧ TapeSpectrum p t F₀ J k x b

def spliceVectorF (w I z o N p u v t F₀ J U k r : Nat) : F :=
  ex (ex (ex (ex (ex (ex (both
    (.all (iffF (.mem 0 6) (both (.mem 0 (w+7)) (headMaskF (w+7) (I+7) (z+7) (o+7) (N+7) (k+7) 0))))
    (both (valF (u+6) (r+6) 4) (both (valF (v+6) (r+6) 3) (both (fixedHeadF (w+6) 4 5 3 2)
    (both (valF (p+6) 4 1) (both (valF (p+6) 2 0)
    (both (internalPassesF (w+6) (U+6) 1) (both (internalPassesF (w+6) (U+6) 0)
    (tapeSpectrumF (p+6) (t+6) (F₀+6) (J+6) (k+6) 4 2))))))))))))))

theorem spliceVectorS (s : Nat → V) (w I z o N p u v t F₀ J U k r : Nat) :
    sat (spliceVectorF w I z o N p u v t F₀ J U k r) s ↔
      SpliceVector (s w) (s I) (s z) (s o) (s N) (s p) (s u) (s v)
        (s t) (s F₀) (s J) (s U) (s k) (s r) := by
  simp only [spliceVectorF,SpliceVector,exS,andS,sat,iffS,headMaskS,valS,fixedHeadS,
    internalPassesS,tapeSpectrumS,push]

def UniformSplices (w a I z o N p u v t F₀ J U D : V) : Prop :=
  RealTests w D ∧ ∀ r, maps r w w → Passes w D r →
    ∀ k, k ∈ a → SpliceVector w I z o N p u v t F₀ J U k r

/-- The same internal dense-open list controls the actual diagrams for
every split of the same two input streams. -/
theorem ObserverDisagreement.uniformSplices (H : ZF V) (hw : omega w)
    (ad : AD w) (ha : ord a) (cnt : emb (el a) (el w))
    (data : FixedDiagram w a L C E Q W P A G K M X B F' R Y q O)
    (lad : ladder w a L) (tw : tower w a L C E Q)
    (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p) (prod : StreamProduct w u v)
    (oθ : ord θ) (ls : MapList X R a θ F₀)
    (gt : graph t (el X) (cls (el X) (meet R a)))
    (rt : ∀ x D, val t x D → rawClass X R a x D)
    (obs : ObserverDisagreement w a L W X O R B E I z o N θ F₀ t T S p u v J)
    (tu : DiagramTests w I z o N X U) :
    ∃ D, UniformSplices w a I z o N p u v t F₀ J U D := by
  obtain ⟨A',ta,read⟩ := chart.pullDiagramTests H hw num bank tu
  apply taggedResidual H hw ad cnt prod (SpliceVector w I z o N p u v t F₀ J U)
    (spliceVectorF 2 3 4 5 6 7 8 9 10 11 12 13 1 0)
    (push w (push I (push z (push o (push N (push p (push u (push v
      (push t (push F₀ (push J fun _ => U)))))))))))
    (by intros; simp only [spliceVectorS,push])
  intro k ka
  obtain ⟨S',g,l,r,mask,ind,D,td,vec⟩ :=
    obs.independentVector H hw ad ha data lad tw num bank chart oθ ls gt rt ka
  obtain ⟨B',tb,pull⟩ := doubleTests H hw ta prod.openProjection ind.splice.openMap
  obtain ⟨C',tc,both'⟩ := intersectTests H hw td tb
  refine ⟨C',tc,?_⟩
  intro s gs pass
  obtain ⟨x,sx⟩ := total prod.fst gs
  obtain ⟨y,sy⟩ := total prod.snd gs
  obtain ⟨b,sb⟩ := total ind.splice.openMap.fn gs
  obtain ⟨A,xA⟩ := total chart.fn (typed prod.fst sx).2
  obtain ⟨B,bB⟩ := total chart.fn (typed ind.splice.openMap.fn sb).2
  obtain ⟨pd,pb⟩ := (both' s).mp pass
  obtain ⟨ok₀,ok₁⟩ := pull s x b sx sb pb
  refine ⟨S',x,y,b,A,B,mask,sx,sy,(ind.splice.atPair sx sy).mp sb,xA,bB,
    (read x A xA).mp ok₀,(read b B bB).mp ok₁,?_⟩
  intro i f d A₀ B₀ fi id' hx hb
  exact vec s i f d A₀ B₀ pd fi id' ((ind.fst s A₀).mpr ⟨x,sx,hx⟩)
    ((ind.snd s B₀).mpr ⟨b,sb,hb⟩)

theorem UniformSplices.read (H : ZF V)
    (mask : ∀ j, j ∈ S' ↔ j ∈ w ∧ HeadMask w I z o N k j)
    (pair' : IndependentChart w X p u v S' g p₄ p₅)
    (all' : UniformSplices w a I z o N p u v t F₀ J U D)
    (ka : k ∈ a) (pass : Passes w D r) (rx : val p₄ r x) (ry : val p₅ r y) :
    Passes w U x ∧ Passes w U y ∧
      ∀ i f b, val F₀ i f → val J i b → (Observed t f x y ↔ le b k) := by
  obtain ⟨S₀,l,m,b,A,B,h,rl,rm,head,lA,bB,pa,pb,vec⟩ :=
    all'.2 r (typed pair'.graphs.1 rx).1 pass k ka
  have eq : S₀ = S' := ext H fun j => (h j).trans (mask j).symm
  subst S₀
  have rA := (pair'.fst r A).mpr ⟨l,rl,lA⟩
  have rB := (pair'.snd r B).mpr ⟨b,(pair'.splice.atPair rl rm).mpr head,bB⟩
  cases unique pair'.graphs.1 rA rx
  cases unique pair'.graphs.2 rB ry
  exact ⟨pa,pb,fun i f d fi id' => vec i f d _ _ fi id' lA bB⟩

#print axioms ObserverDisagreement.uniformSplices
#print axioms UniformSplices.read
end IU4102.Native
