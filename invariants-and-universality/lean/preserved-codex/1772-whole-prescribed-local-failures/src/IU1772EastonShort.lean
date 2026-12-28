import IU1772HeadsProduct
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Easton
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}
variable {P : InternalForcing M}
theorem joint_small (W : Space M) (h : Hyp M D L) (hn : Indexed M n)
    (r : Regular M n) (im : I ∈ n) (am : A ∈ M) (sm : SmallIn M n A) :
    SmallIn M n (prod I A) := by
  obtain ⟨j,w,_,b⟩ := sm
  have v : ∃ k ∈ n, I ⊆ k ∧ j ⊆ k := by
    rcases comparable (r.1.1.sub im) (r.1.1.sub w) with x|x
    · exact ⟨_,w,x,fun _ z => z⟩
    exact ⟨_,im,fun _ z => z,x⟩
  obtain ⟨k,q,s,t⟩ := v
  have i₁ := W.down hn.1 im
  have j₁ := W.down hn.1 w
  have k₁ := W.down hn.1 q
  have c := times W i₁ k₁ am k₁ (identity_below W i₁ s)
    (compose_injections W am j₁ k₁ b (identity_below W j₁ t))
  obtain ⟨a,l,u,p⟩ := small_square W h hn r q
  exact ⟨a,l,u,compose_injections W (W.prod i₁ am) (W.prod k₁ k₁) (W.down hn.1 l) c p⟩

theorem meet_small (W : Space M) (nm : n ∈ M) (on' : OrdinalSet n)
    (idx : Indexed M P.carrier) (cl : ClosedAt P n)
    (xm : X ∈ M) (sm : SmallIn M n X) (rm : R ∈ M) (ds : DenseList P X R) (p : P.Conditions) :
    ∃ q, P.le q p ∧ ∀ x ∈ X, ∃ z : P.Conditions, pair x z.val ∈ R ∧ P.le q z := by
  obtain ⟨I,k,_,f,m,b⟩ := sm
  have im := W.down nm k
  let Y := pairSep (fun i y => ∀ x ∈ X, pair x i ∈ f → pair x y ∈ R) I P.carrier
  have a := (two rm xm).cons m
  have ym : Y ∈ M := relation W im P.carrier_mem a _
    (Test.every W (parameter a 2).up.up ((Test.edge W Slot.new Slot.new.up.up
      (parameter a 0).up.up.up).imp (Test.edge W Slot.new Slot.new.up (parameter a 1).up.up.up)))
  have d : DenseList P I Y := by
    intro i u r
    by_cases e : ∃ x ∈ X, pair x i ∈ f
    · obtain ⟨x,hx,l⟩ := e
      obtain ⟨s,t,w⟩ := ds _ hx r
      exact ⟨s,t,rel_pair.mpr ⟨u,s.property,fun _ _ g => (b.2 _ _ _ l g) ▸ w⟩⟩
    exact ⟨r,P.refl r,rel_pair.mpr ⟨u,r.property,fun _ hx l => (e ⟨_,hx,l⟩).elim⟩⟩
  obtain ⟨_,_,_,q,l,v⟩ := meet_list W nm on' idx cl k ym d p
  refine ⟨q,l,?_⟩
  intro x hx
  obtain ⟨i,t,_⟩ := b.1.2 _ hx
  obtain ⟨z,_,c,w⟩ := v _ (pair_mem_prod.mp (b.1.1 t)).2
  exact ⟨z,(rel_pair.mp c).2.2 _ hx t,w⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Easton
end
