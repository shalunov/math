import IU1772SignedBlock
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 4600000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed
open IUActualGroundForcing ZFSet
variable {M D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}

/-! Project the actual zero prefix to its preparation. The height matrix
lives on the preparation and is pulled back, never evaluated at a later
condition. No elementary-hull assertion is made for an arbitrary matrix. -/

variable (W : Space M) (P Q : InternalForcing M)
def front (G : Set (together W P Q).Conditions) : Set P.Conditions :=
  {p | ∃ f ∈ Q.carrier, ∃ r ∈ G, r.val = pair p.val f}

theorem front_generic {G : Set (together W P Q).Conditions} (hG : Generic (together W P Q) G) :
    Generic P (front W P Q G) := by
  constructor
  · obtain ⟨r,hr⟩ := hG.nonempty
    obtain ⟨a,ha,f,hf,e⟩ := mem_prod.mp r.property
    exact ⟨⟨_,ha⟩,_,hf,_,hr,e⟩
  · rintro a b ⟨f,hf,r,hr,er⟩ ⟨g,hg,s,hs,es⟩
    obtain ⟨v,hv,vr,vs⟩ := hG.directed hr hs
    obtain ⟨c,hc,l,hl,ev⟩ := mem_prod.mp v.property
    unfold InternalForcing.le at vr vs
    rw [ev,er] at vr
    rw [ev,es] at vs
    exact ⟨⟨_,hc⟩,⟨_,hl,_,hv,ev⟩,((together_le W P Q hc hl a.property hf).mp vr).1,
      ((together_le W P Q hc hl b.property hg).mp vs).1⟩
  · rintro a b ⟨f,hf,r,hr,er⟩ le
    let s : (together W P Q).Conditions := ⟨pair b.val f,pair_mem_prod.mpr ⟨b.property,hf⟩⟩
    refine ⟨_,hf,s,hG.upward hr ?_,rfl⟩
    unfold InternalForcing.le
    rw [er]
    exact (together_le W P Q a.property hf b.property hf).mpr ⟨le,Q.refl ⟨f,hf⟩⟩
  · intro D hd sub dense
    have m := W.prod hd Q.carrier_mem
    have l : prod D Q.carrier ⊆ (together W P Q).carrier := by
      intro x hx
      obtain ⟨a,ha,f,hf,rfl⟩ := mem_prod.mp hx
      exact pair_mem_prod.mpr ⟨sub ha,hf⟩
    have d (p : (together W P Q).Conditions) : ∃ q,
        (together W P Q).le q p ∧ q.val ∈ prod D Q.carrier := by
      obtain ⟨a,ha,f,hf,e⟩ := mem_prod.mp p.property
      obtain ⟨b,le,k⟩ := dense ⟨a,ha⟩
      refine ⟨⟨pair b.val f,pair_mem_prod.mpr ⟨b.property,hf⟩⟩,?_,pair_mem_prod.mpr ⟨k,hf⟩⟩
      unfold InternalForcing.le
      rw [e]
      exact (together_le W P Q b.property hf ha hf).mpr ⟨le,Q.refl ⟨f,hf⟩⟩
    obtain ⟨r,hr,k⟩ := hG.meets m l d
    obtain ⟨a,ha,f,hf,e⟩ := mem_prod.mp k
    exact ⟨⟨a,sub ha⟩,⟨_,hf,_,hr,e⟩,ha⟩

def pull (M X C U : ZFSet.{u}) :=
  pairSep (fun a p => split M p fun b _ => pair a b ∈ U) X C

include W in
theorem pull_mem (hx : X ∈ M) (hc : C ∈ M) (hu : U ∈ M) : pull M X C U ∈ M := by
  have v := two hu hx
  exact relation W hx hc v _ (splitTest W (ctx := (root M (push U (fun _ => X))).more.more)
    Slot.new (fun z b _ => pair z.2.1 b ∈ U)
    (Test.edge W Slot.new.up.up.up Slot.new.up (parameter v 0).up.up.up.up))

theorem pull_read {G : Set (together W P Q).Conditions} (ha : a ∈ X) :
    (∃ p ∈ G, pair a p.val ∈ pull M X (together W P Q).carrier U) ↔
      ∃ p ∈ front W P Q G, pair a p.val ∈ U := by
  constructor
  · rintro ⟨r,hr,k⟩
    obtain ⟨p,hp,f,hf,e⟩ := mem_prod.mp r.property
    rw [e] at k
    exact ⟨⟨p,hp⟩,⟨f,hf,r,hr,e⟩,(split_iff.mp (rel_pair.mp k).2.2).2.2⟩
  · rintro ⟨p,⟨f,hf,r,hr,e⟩,k⟩
    refine ⟨r,hr,rel_pair.mpr ⟨ha,r.property,?_⟩⟩
    rw [e]
    exact split_iff.mpr ⟨P.down P.carrier_mem p.property,Q.down Q.carrier_mem hf,k⟩

def lifted (W : Space M) (P Q : InternalForcing M) (n t K : ZFSet.{u}) :=
  pull M (prod t t) (together W P Q).carrier (windows M P.carrier n t K)

theorem lifted_mem (hn : n ∈ M) (ht : t ∈ M) (hk : K ∈ M) : lifted W P Q n t K ∈ M :=
  pull_mem W (W.prod ht ht) (together W P Q).carrier_mem (windows_mem W P.carrier_mem hn ht hk)

theorem lifted_names (B : GroundZF M) (hn : n ∈ M) (ht : t ∈ M) (hk : K ∈ M)
    (sub : K ⊆ prod (prod t t) P.carrier) :
    ∃ Z : Code P, ∃ U : Code (together W P Q), ReadsTable P K Z ∧
      ReadsTable (together W P Q) (lifted W P Q n t K) U ∧
      ∀ {G : Set (together W P Q).Conditions}, Generic (together W P Q) G →
        ∀ x ∈ t, ∀ z ∈ t, pair x z ∈ U.get G ↔ x ∈ z ∧
          ∃ s ∈ t, Index M n t x s ∧ pair s z ∈ Z.get (front W P Q G) := by
  have m := W.prod ht ht
  obtain ⟨Z,zz⟩ := reify P B m hk sub
  obtain ⟨A,aa⟩ := reify (together W P Q) B m (lifted_mem W P Q hn ht hk) rel_sub
  refine ⟨Z,A,zz,aa,?_⟩
  intro G hG x hx z hz
  have g := front_generic W P Q hG
  rw [aa hG,lifted,pull_read W P Q (pair_mem_prod.mpr ⟨hx,hz⟩)]
  constructor
  · rintro ⟨p,hp,h⟩
    obtain ⟨l,s,hs,i,e⟩ := (window_iff W ht hx hz p.property).mp h
    exact ⟨l,s,hs,i,(zz g _).mpr ⟨p,hp,e⟩⟩
  · rintro ⟨l,s,hs,i,h⟩
    obtain ⟨p,hp,e⟩ := (zz g _).mp h
    exact ⟨p,hp,(window_iff W ht hx hz p.property).mpr ⟨l,s,hs,i,e⟩⟩

/-- Restrict the raw guest matrix to exactly the zero prefix. The unique
earlier support is empty and is restored in the lookup. -/
def zeroMatrix (t C K : ZFSet.{u}) :=
  pairSep (fun a p => pair a (pair p ∅) ∈ K) (prod t t) C

include W in
theorem zero_mem (ht : t ∈ M) (hc : C ∈ M) (hk : K ∈ M) : zeroMatrix t C K ∈ M := by
  have v := two (empty_mem W ht) hk
  exact relation W (W.prod ht ht) hc v _
    (atTest W (parameter v 1).up.up Slot.new.up Slot.new (parameter v 0).up.up)

theorem zero_iff (ha : a ∈ prod t t) (hp : p ∈ C) :
    pair a p ∈ zeroMatrix t C K ↔ pair a (pair p ∅) ∈ K :=
  rel_pair.trans ((and_iff_right ha).trans (and_iff_right hp))

theorem short_zero (h : f ∈ Short M n (entries ∅ t)) : f = ∅ := by
  apply (eq_empty _).mpr
  intro a k
  obtain ⟨i,hi,_⟩ := mem_prod.mp ((short_iff.mp h).1 k)
  exact notMem_empty _ hi

end MixedBV.Ground.Relative.Native.Signed
end
