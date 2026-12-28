import IU1772PreserveShell
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 900000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Preserve
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

theorem shell_bound (W : Space M) (H : Hyp M D L) (hr : Indexed M r)
    (ir : Initial M r) (high : High r r)
    (small : ∀ i ∈ r, SmallIn M r (prod i i)) : Below M (prod r r) r := by
  obtain ⟨f,m,q⟩ := shell_order W H hr ir high
  have o := ir.1
  have sq := W.prod hr.1 hr.1
  let R := pairSep (fun x i => pair i x ∈ f) (prod r r) r
  have rm : R ∈ M := relation W sq hr.1 (two m sq) _
    (Test.edge W Slot.new Slot.new.up (parameter (two m sq) 0).up.up)
  refine thin_relation W sq hr rm ?_ ?_
  · intro z zr
    obtain ⟨x,h,y,l,rfl⟩ := mem_prod.mp zr
    obtain ⟨k,kr,xk,yk⟩ := join_cut o high h l
    by_contra! no
    have b (i) (hi : i ∈ r) (a) (p : pair i a ∈ f) : a ∈ prod k k := by
      refine (q.2 _ hi _ p).2 k kr _ zr (pair_mem_prod.mpr ⟨xk,yk⟩) ?_
      intro j ji e
      have jr := o.1 _ hi _ ji
      exact no _ jr (rel_pair.mpr ⟨zr,jr,(part_pair.mp e).1⟩)
    have inj : Injects r (prod k k) f := by
      refine ⟨⟨?_,q.1.2⟩,?_⟩
      · intro p v
        obtain ⟨i,hi,a,_,rfl⟩ := mem_prod.mp (q.1.1 v)
        exact pair_mem_prod.mpr ⟨hi,b _ hi _ v⟩
      intro i j p a d
      obtain ⟨hi,m⟩ := pair_mem_prod.mp (q.1.1 a)
      have hj := (pair_mem_prod.mp (q.1.1 d)).1
      rcases o.2.2 _ hi _ hj with ij|ij|ij
      · exact ((q.2 _ hj _ d).1 _ ij (part_pair.mpr ⟨a,ij,m⟩)).elim
      · exact ij
      exact ((q.2 _ hi _ a).1 _ ij (part_pair.mpr ⟨d,ij,m⟩)).elim
    obtain ⟨j,jr,_,v⟩ := small _ kr
    have km := W.down hr.1 kr
    exact ir.2 _ jr (compose_injections W hr.1 (W.prod km km) (W.down hr.1 jr)
      ⟨_,m,inj⟩ v)
  intro a b i s t
  obtain ⟨_,ie,k⟩ := rel_pair.mp s
  exact (q.1.2 _ ie).unique k (rel_pair.mp t).2.2

theorem product_bound (W : Space M) (xm : X ∈ M) (tm : t ∈ M) (b : Below M X t)
    (s : Below M (prod t t) t) : Below M (prod X X) t :=
  compose_injections W (W.prod xm xm) (W.prod tm tm) tm (times W xm tm xm tm b b) s
end MixedBV.Ground.Relative.Native.Signed.Fusion.Preserve
end
