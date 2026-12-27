import IU1772SignedOffsite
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

/-! The restored raw cut for stage zero, and its surviving parameters
under a change of any of the selected sites. -/

theorem zero_cut (W : Space M) (hn : n ∈ M) (ht : t ∈ M) 
    (h : f ∈ Short M n (entries e t)) :
    trim ∅ t f ∈ Short M n (entries ∅ t) ∧
      pair p (trim ∅ t f) ∈ raw M C n t e ↔ p ∈ C := by
  have l := trim_small W hn (empty_mem W ht) ht h
  have m : trim ∅ t f ∈ Short M n (entries e t) := by
    obtain ⟨_,a,b⟩ := short_iff.mp l
    refine short_iff.mpr ⟨?_,a,b⟩
    rw [trim_at_zero]
    exact fun _ k => (notMem_empty _ k).elim
  exact ⟨fun k => (pair_mem_prod.mp k.2).1,fun k => ⟨l,pair_mem_prod.mpr ⟨k,m⟩⟩⟩

theorem actual_lookup (ha : a ∈ prod t t) (hp : p ∈ C) :
    pair a p ∈ zeroMatrix t C K ↔ pair a (pair p (trim ∅ t f)) ∈ K := by
  rw [trim_at_zero]
  exact zero_iff ha hp

variable {S : ZFSet.{u}} (b0 : Bank M D U A R) (hs : S ∈ M) (sub : S ⊆ D)
  (hi : i ∈ D) (out : i ∉ S) (P : InternalForcing M)
theorem splice_maps :
    let b := joined b0 hs sub hi out P
    let C := b.forcing.carrier
    let L := (b.left hs (old_in i)).carrier
    let T := (b.right hs).carrier
    let E := pairSep (Join M) C (prod L T)
    let F := pairSep (fun t p => Join M p t) (prod L T) C
    E ∈ M ∧ F ∈ M ∧ IsFunc C (prod L T) E ∧ IsFunc (prod L T) C F ∧
    ∀ p : b.forcing.Conditions, ∀ q : (b.left hs (old_in i)).Conditions,
      ∃ r : b.forcing.Conditions, b.project hs (old_in i) r = q ∧
        b.read (mem_insert i S) r = b.read (mem_insert i S) p ∧
        (b.forcing.le r p ↔ (b.left hs (old_in i)).le q (b.project hs (old_in i) p)) := by
  intro b C L T E F
  obtain ⟨e,f,_⟩ := b.factor_codes hs (old_in i)
  obtain ⟨l,t⟩ := b.factor_functions hs (old_in i)
  refine ⟨e,f,l,t,?_⟩
  intro p q
  obtain ⟨r,eq,h,k,_⟩ := b.replace_cut hs (old_in i) p q
  refine ⟨r,h,?_,k⟩
  have a := b.read_edge (mem_insert i S) p
  have m := (pair_mem_prod.mp ((b.carrier_read.mp p.property).2.1.1 a)).2
  have y : pair i (b.read (mem_insert i S) p).val ∈ r.val := by
    rw [eq]
    exact mem_union.mpr (.inr (part_pair.mpr ⟨a,mem_sdiff.mpr ⟨mem_insert _ _,out⟩,m⟩))
  exact Subtype.ext (((b.carrier_read.mp r.property).2.1.2 i (mem_insert i S)).unique
    (b.read_edge (mem_insert i S) r) y)

theorem raw_image (W : Space M) (Q : InternalForcing M)
    (hn : n ∈ M) (ht : t ∈ M) (hk : K ∈ M) (hv : V ∈ M)
    (hd : D ∈ M) (ho : OrdinalSet D) (dn : D ∈ n) (hi : i ∈ D)
    (hp : p ∈ P.carrier) (hq : pair a f ∈ Q.carrier)
    (ha : a ∈ M) (hf : f ∈ M) (hx : x ∈ t) (hz : z ∈ t)
    (edge : pair z z ∈ f) (lt : x ∈ z) (hs : j ∈ t) (idx : Index M n t x j)
    (event : pair (pair j z) p ∈ V) :
    let d := stageInput W P Q hn ht hk hv
    pair (pair p (pair a f)) {pair ∅ (image x z)} ∈ d.next.carrier := by
  intro d
  let A := together W P Q
  let v : A.Conditions := ⟨pair p (pair a f),pair_mem_prod.mpr ⟨hp,hq⟩⟩
  have s : image x z ∈ letters t := shapes.mpr (.inl ⟨x,hx,z,hz,rfl⟩)
  have pm := P.down P.carrier_mem hp
  have cell : pair (pair x z) v.val ∈ lifted W P Q n t V :=
    rel_pair.mpr ⟨pair_mem_prod.mpr ⟨hx,hz⟩,v.property,split_iff.mpr
      ⟨pm,W.pairing ha hf,(window_iff W ht hx hz hp).mpr ⟨lt,_,hs,idx,event⟩⟩⟩
  have fst : pair (pair x x) v.val ∈ request M t A.carrier K :=
    (guest_bit W ht hx hx v.property).mpr (.inl rfl)
  have snd : pair (pair z z) v.val ∈ host M t A.carrier :=
    (host_bit W (pair_mem_prod.mpr ⟨hz,hz⟩) (show pair p (pair a f) ∈ A.carrier from v.property)
      pm ha hf).mpr edge
  refine (d.singleton_iff v.property s hd ho dn hi).mpr
    ⟨(image_iff W ht hx hz).mpr ⟨lt,pos_yes (P := A) (p := v) cell⟩,
     (two_images W ht hx hx hz hz).mpr ⟨by simp,?_⟩⟩
  exact yes_agree (P := A) (p := v) (pos_yes (P := A) (p := v) fst) (pos_yes (P := A) (p := v) snd)

end MixedBV.Ground.Relative.Native.Signed
end
