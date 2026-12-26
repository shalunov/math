import IU892MCategory
import IU892DMeasureHull
import IU892DPairAppend
import IU892DBaireCat

/-! One step of a rational measure game on the model's binary tree.
Cylinder p s a denotes exactly the restriction of the set a to the
prefix s. The two children are the actual extensions by zero and one.
The two rational stakes use a common denominator. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000

open FirstOrder Language
namespace IU.SmallTests
universe u
variable {M : Type u} [L.Structure M]

variable {w c a b p s l r u v k z o mu i j : M}

theorem ZF.cylinder (Z : ZF M) (a s : M) : ∃ p, Cylinder p s a :=
  Z.cut a (fun e => Sub (e (param s)) (e arg)) (by apply D.sub)

theorem Cylinder.borel (Z : ZF M) (ha : BorelSet a c w) (hs : Word s w)
    (hp : Cylinder p s a) : BorelSet p c w := by
  obtain ⟨t,ht⟩ := Z.cylinder c s
  have ht' : BorelSet t c w := ⟨fun x hx => ((ht x).mp hx).1,
    fun _ h => h.2 t s hs ht⟩
  obtain ⟨e,he⟩ := Z.diff c t
  refine ha.relative_diff Z (ht'.diff he) ?_
  intro x
  rw [hp x,he x,ht x]
  constructor
  · exact fun h => ⟨h.1,fun k => k.2 ⟨k.1,h.2⟩⟩
  · rintro ⟨hx,hn⟩
    exact ⟨hx,Classical.byContradiction fun h => hn ⟨ha.1 _ hx,fun e => h e.2⟩⟩

theorem Cylinder.child (Z : ZF M) (hp : Cylinder p s a) (hl : Pairing.Extend l s k z)
    (hu : Cylinder u l a) (x : M) : x ∈ₘ u ↔ x ∈ₘ p ∧ Get x k z := by
  rw [hu x,hp x]
  constructor
  · rintro ⟨hxa,hlx⟩
    obtain ⟨q,hq⟩ := Z.op k z
    exact ⟨⟨hxa,fun t ht => hlx t ((hl t).mpr (.inl ht))⟩,
      q,hq,hlx q ((hl q).mpr (.inr hq))⟩
  · rintro ⟨⟨hxa,hsx⟩,hx⟩
    exact ⟨hxa,fun t ht => ((hl t).mp ht).elim (hsx t) (fun h => (h.read Z x).mp hx)⟩

theorem Cylinder.partition (Z : ZF M) (hc : PowerOf c w b) (ha : Sub a c)
    (hz : EmptySet z) (ho : Succ o z) (hb : Succ b o) (hk : k ∈ₘ w)
    (hl : Pairing.Extend l s k z) (hr : Pairing.Extend r s k o)
    (hp : Cylinder p s a) (hu : Cylinder u l a) (hv : Cylinder v r a) :
    DisjointIn u v ∧ JoinSet p u v := by
  have hz' := One.single (o := o) ⟨z,hz,ho⟩ hz Z
  have hx (x : M) (h : x ∈ₘ p) := (hc x).mp (ha _ ((hp x).mp h).1)
  constructor
  · intro x hxu hxv
    obtain ⟨hxp,hxk⟩ := (hp.child Z hl hu x).mp hxu
    have hxo := ((hp.child Z hr hv x).mp hxv).2
    have eq := (hx x hxp).single hxk hxo
    exact Z.irrefl o (eq ▸ (hz' z).mpr rfl)
  · intro x
    rw [hp.child Z hl hu x,hp.child Z hr hv x]
    constructor
    · intro hxp
      obtain ⟨d,hd⟩ := (hx x hxp).total hk
      rcases (hb d).mp ((hx x hxp).range hd) with e | e
      · exact .inl ⟨hxp,(hz' d).mp e ▸ hd⟩
      · exact .inr ⟨hxp,e ▸ hd⟩
    · exact fun h => h.elim And.left And.left

/-- Expand the probability axiom for the original sets, including
the zero numerator option even for a child of zero measure. -/
theorem Probability.split (hm : Probability mu c w) (hu : BorelSet u c w)
    (hv : BorelSet v c w) (hd : DisjointIn u v) (hj : JoinSet p u v)
    (hij : RatCode i j w) :
    PositiveAt mu p i j ↔
      ∃ d m n h, RatCode m d w ∧ n ∈ₘ w ∧ h ∈ₘ w ∧
        (EmptySet m ∨ PositiveAt mu u m d) ∧ (EmptySet n ∨ PositiveAt mu v n d) ∧
        SumNat h m n ∧ RatLess i j h d := by
  obtain ⟨s,hs,hmap,_,_,_,hadd,_⟩ := hm
  obtain ⟨x,hx⟩ := hmap.2.1 _ ((hs u).mpr hu)
  obtain ⟨y,hy⟩ := hmap.2.1 _ ((hs v).mpr hv)
  obtain ⟨t,ht⟩ := hmap.2.1 _ ((hs p).mpr (BorelSet.join hj hu hv))
  have read (a r : M) (hr : Get mu a r) (m d : M) :
      PositiveAt mu a m d ↔ Get r m d := by
    constructor
    · rintro ⟨r',hr',he⟩
      exact hmap.2.2 _ _ _ hr' hr ▸ he
    · exact fun h => ⟨r,hr,h⟩
  rw [read p t ht, hadd _ _ _ _ _ _ hx hy hd hj ht i j hij]
  simp only [BelowSum,read u x hx,read v y hy]

theorem Cylinder.positiveAt_split (Z : ZF M) (hw : Omega w) (hc : PowerOf c w b)
    (hm : Probability mu c w) (ha : BorelSet a c w)
    (hz : EmptySet z) (ho : Succ o z) (hb : Succ b o) (hk : k ∈ₘ w) (hs : MapTo s k b)
    (hl : Pairing.Extend l s k z) (hr : Pairing.Extend r s k o)
    (hp : Cylinder p s a) (hu : Cylinder u l a) (hv : Cylinder v r a)
    (hij : RatCode i j w) :
    PositiveAt mu p i j ↔
      ∃ d m n h, RatCode m d w ∧ n ∈ₘ w ∧ h ∈ₘ w ∧
        (EmptySet m ∨ PositiveAt mu u m d) ∧ (EmptySet n ∨ PositiveAt mu v n d) ∧
        SumNat h m n ∧ RatLess i j h d := by
  obtain ⟨k',hk'⟩ := Z.succ k
  have hkw := hw.1.2 _ _ hk hk'
  have hbin : Binary b := ⟨z,o,hz,ho,hb⟩
  have hzb := (hb z).mpr (.inl ((ho z).mpr (.inr rfl)))
  have hob := (hb o).mpr (.inr rfl)
  obtain ⟨hd,hj⟩ := hp.partition Z hc ha.1 hz ho hb hk hl hr hu hv
  exact hm.split (hu.borel Z ha ⟨b,k',hbin,hkw,Pairing.extend_map Z hs hzb hk' hl⟩)
    (hv.borel Z ha ⟨b,k',hbin,hkw,Pairing.extend_map Z hs hob hk' hr⟩) hd hj hij

/-- One pair of children and one partition serve every rational
probe of the parent. No positivity is required of either cell. -/
theorem split_cylinder (Z : ZF M) (hw : Omega w) (hc : CantorSpace c w)
    (hm : Probability mu c w) (ha : BorelSet a c w) (hs : Word s w) :
    ∃ z o b k l r p u v, EmptySet z ∧ Succ o z ∧ Succ b o ∧ PowerOf c w b ∧
      k ∈ₘ w ∧ MapTo s k b ∧ Pairing.Extend l s k z ∧ Pairing.Extend r s k o ∧
      Word l w ∧ Word r w ∧ Cylinder p s a ∧ Cylinder u l a ∧ Cylinder v r a ∧
      BorelSet p c w ∧ BorelSet u c w ∧ BorelSet v c w ∧ DisjointIn u v ∧ JoinSet p u v ∧
      ∀ i j, RatCode i j w → (PositiveAt mu p i j ↔
        ∃ d m n h, RatCode m d w ∧ n ∈ₘ w ∧ h ∈ₘ w ∧
          (EmptySet m ∨ PositiveAt mu u m d) ∧ (EmptySet n ∨ PositiveAt mu v n d) ∧
          SumNat h m n ∧ RatLess i j h d) := by
  obtain ⟨b,hbin,hc⟩ := hc
  obtain ⟨b',k,hbin',hk,hsk⟩ := id hs
  have eq := BaireCat.same_binary Z hbin' hbin
  subst b'
  obtain ⟨z,o,hz,ho,hb⟩ := id hbin
  obtain ⟨l,hl⟩ := Pairing.extend Z s k z
  obtain ⟨r,hr⟩ := Pairing.extend Z s k o
  obtain ⟨k',hk'⟩ := Z.succ k
  have hkw := hw.1.2 _ _ hk hk'
  have hzb := (hb z).mpr (.inl ((ho z).mpr (.inr rfl)))
  have hob := (hb o).mpr (.inr rfl)
  have hwl : Word l w := ⟨b,k',hbin,hkw,Pairing.extend_map Z hsk hzb hk' hl⟩
  have hwr : Word r w := ⟨b,k',hbin,hkw,Pairing.extend_map Z hsk hob hk' hr⟩
  obtain ⟨p,hp⟩ := Z.cylinder a s
  obtain ⟨u,hu⟩ := Z.cylinder a l
  obtain ⟨v,hv⟩ := Z.cylinder a r
  obtain ⟨hd,hj⟩ := hp.partition Z hc ha.1 hz ho hb hk hl hr hu hv
  have hbu := hu.borel Z ha hwl
  have hbv := hv.borel Z ha hwr
  exact ⟨z,o,b,k,l,r,p,u,v,hz,ho,hb,hc,hk,hsk,hl,hr,hwl,hwr,hp,hu,hv,hp.borel Z ha hs,
    hbu,hbv,hd,hj,fun _ _ h => hm.split hbu hbv hd hj h⟩

#check Probability.split
#check Cylinder.partition
#check Cylinder.positiveAt_split
#check split_cylinder
#print axioms ZF.cylinder
#print axioms Cylinder.borel
#print axioms Cylinder.child
#print axioms Cylinder.partition
#print axioms Probability.split
#print axioms Cylinder.positiveAt_split
#print axioms split_cylinder
end IU.SmallTests
