import IU1772ThinIndex
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Thin
open IUActualGroundForcing ZFSet
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {d h l s Z I B₀ : ZFSet.{u}}
variable {P : InternalForcing M}


def Padded (N p : ZFSet.{u}) := ReadRows N p (fun a _ b _ => b ⊆ a)

def PaddedCC (P : InternalForcing M) (t : ZFSet.{u}) :=
  ∀ f ∈ M, IsFunc t P.carrier f → (∀ i p, pair i p ∈ f → Padded M p) →
    ∃ i ∈ t, ∃ j ∈ t, i ∈ j ∧ ∃ p q : P.Conditions, pair i p.val ∈ f ∧ pair j q.val ∈ f ∧
      Compatible P p q

theorem strengthen_cc (W : Space M) (ht : t ∈ M) (idx : Indexed M P.carrier)
    (pad : ∀ p : P.Conditions, ∃ q, P.le q p ∧ Padded M q.val)
    (cc : PaddedCC P t) : ChainCondition P t := by
  intro F fm fn
  let A := pairSep (fun i q => Padded M q ∧ ∃ p ∈ P.carrier,
    pair i p ∈ F ∧ pair q p ∈ P.orderCode) t P.carrier
  have v := (two P.carrier_mem P.order_mem).cons fm
  have am : A ∈ M := relation W ht P.carrier_mem v _
    ((rowsTest W Slot.new (fun _ a _ b _ => b ⊆ a)
      (subTest W Slot.new.up Slot.new.up.up.up)).and
      (Test.someIn W (parameter v 1).up.up
        ((Test.edge W Slot.new.up.up Slot.new (parameter v 0).up.up.up).and
          (Test.edge W Slot.new.up Slot.new (parameter v 2).up.up.up))))
  have total (i) (k : i ∈ t) : ∃ q ∈ P.carrier, pair i q ∈ A := by
    obtain ⟨p,l,_⟩ := fn.2 _ k
    have h := (pair_mem_prod.mp (fn.1 l)).2
    obtain ⟨q,m,r⟩ := pad ⟨p,h⟩
    exact ⟨_,q.property,rel_pair.mpr ⟨k,q.property,r,p,h,l,m⟩⟩
  obtain ⟨g,gm,gn,s⟩ := selected_fn W ht idx am total
  obtain ⟨i,l,j,h,ij,p,q,k,m,u,up,uq⟩ := cc g gm gn (fun _ _ e => (rel_pair.mp (s _ _ e)).2.2.1)
  obtain ⟨a,ha,fa,pa⟩ := (rel_pair.mp (s _ _ k)).2.2.2
  obtain ⟨b,hb,fb,qb⟩ := (rel_pair.mp (s _ _ m)).2.2.2
  exact ⟨i,l,j,h,ij,⟨_,ha⟩,⟨_,hb⟩,fa,fb,u,P.trans up pa,P.trans uq qb⟩

variable (d₀ : Data M D L V T E J X Y) (hi : i ∈ D) (lbl : Labels L V T E i n t e)
local notation "P₀" => Bank.site (Data.bank d₀) hi
local notation "U₀" => upper d₀ lbl
variable {G : Set (Bank.site (Data.bank d₀) hi).Conditions} (gen : Generic (Bank.site (Data.bank d₀) hi) G)
local notation "G₀" => upperFilter P₀ U₀ G
local notation "N₀" => extension U₀ G₀
variable (B : GroundZF M)

local notation "gu₀" => upper_generic d₀ hi lbl gen
local notation "Q₀" => quotient P₀ U₀ B gu₀
local notation "H₀" => residual P₀ U₀ B gu₀ G
local notation "ori" => original P₀ U₀ B gu₀

include gen in
theorem active_top (h : Hyp M D L) (bm : b ∈ M) (l : b ⊆ e) (s : SmallIn M n b) :
    ∃ q ∈ G₀, split M q.val (fun a _ => b ⊆ a) := by
  have W := d₀.space
  have hn := indexed_part W (base_index W h) d₀.ordinal lbl.1
  have ht := indexed_part W (base_index W h) d₀.ordinal lbl.2.1
  obtain ⟨dn,reg,nt,_⟩ := d₀.true_labels hi lbl
  have rt := successor_regular W h hn reg dn hi ht nt
  obtain ⟨k,kn,o,w⟩ := s
  have sb : SmallIn M t b := ⟨k,rt.1.1.1 _ nt.1 _ kn,o,w⟩
  have v := two bm ht.1
  obtain ⟨A,m,r⟩ := select W (U₀).carrier_mem v
    (splitTest W input (fun _ a _ => b ⊆ a) (subTest W (parameter v 0).up.up Slot.new.up))
  have step (p : (U₀).Conditions) : ∃ q, (U₀).le q p ∧ q.val ∈ A := by
    obtain ⟨a,_,f,_,eq,u⟩ := mem_pairSep.mp p.property
    have cp : pair a f ∈ (U₀).carrier := eq ▸ p.property
    obtain ⟨am,fm,_⟩ := (top_iff d₀ lbl).mp cp
    have ab := W.union am bm
    have u' : Tier M e t t (a ∪ b) f := by
      refine ⟨fun _ j => (mem_union.mp j).elim (fun p => u.1 p) (fun p => l p),?_,
        small_union W ht.1 rt am bm u.2.2.1 sb,u.2.2.2⟩
      intro z hz
      obtain ⟨j,a,x,b,rfl⟩ := mem_prod.mp (u.2.1 hz)
      exact pair_mem_prod.mpr ⟨mem_union.mpr (.inl a),b⟩
    have cq := (top_iff d₀ lbl).mpr ⟨ab,fm,u'⟩
    refine ⟨⟨_,cq⟩,?_,(r _).mpr ⟨cq,split_iff.mpr ⟨ab,fm,fun _ k => mem_union.mpr (.inr k)⟩⟩⟩
    unfold InternalForcing.le
    rw [eq]
    exact (top_order d₀ lbl cq cp).mpr
      ⟨fun _ k => mem_union.mpr (.inl k),fun _ k => k,fun _ _ _ _ _ _ => Iff.rfl⟩
  obtain ⟨q,gq,k⟩ := (gu₀).meets m (fun _ h => ((r _).mp h).1) step
  exact ⟨_,gq,((r _).mp k).2⟩

theorem pad_fiber (h : Hyp M D L) (p : (Q₀).Conditions) :
    ∃ q, (Q₀).le q p ∧ Padded N₀ q.val := by
  have gm := ground_subset_extension U₀ (B.basic.checkFragment U₀) gu₀
  obtain ⟨a,_,f,_,b,bm,g,gg,ep,_,u,_⟩ := (d₀.site_iff hi lbl).mp (ori p).property
  obtain ⟨q,gq,r,eq⟩ := (over_iff (P := P₀) (Q := U₀) (G := G₀) |>.mp p.property).2
  obtain ⟨s,gs,l⟩ := active_top d₀ hi lbl gen h bm u.1 u.2.2.1
  obtain ⟨z,gz,zq,zs⟩ := (gu₀).directed gq gs
  obtain ⟨w,le,e⟩ := top_lift d₀ hi lbl (ori p) q z eq zq
  have m : w.val ∈ (Q₀).carrier := (over_iff (P := P₀) (Q := U₀) (G := G₀)).mpr ⟨w.property,z,gz,r,e⟩
  refine ⟨⟨_,m⟩,(le_iff P₀ U₀ B gu₀ (p := ⟨_,m⟩) (q := p)).mpr le,?_⟩
  obtain ⟨c,cm,d,dm,ez,j,_,k,_,es,lock⟩ := (rel_pair.mp zs).2.2
  rw [es] at l
  have er := (pair_inj.mp (eq.symm.trans ep)).2
  change Padded N₀ w.val
  rw [e,ez,er]
  exact rows_iff.mpr ⟨gm cm,gm dm,gm bm,gm gg,fun _ k => lock.1 ((split_iff.mp l).2.2 k)⟩

end MixedBV.Ground.Relative.Native.Signed.Fusion.Thin
end
