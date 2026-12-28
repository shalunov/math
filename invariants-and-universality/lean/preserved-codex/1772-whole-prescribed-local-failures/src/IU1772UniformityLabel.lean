import IU1772UniformityHeight
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 6000000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Uniformity
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {d l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}
variable {P : InternalForcing M} {G : Set P.Conditions}

variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

def Label (N χ X D J k x : ZFSet.{u}) :=
  ∃ q ∈ N, pair q k ∈ J ∧ split N q fun i b =>
    ∃ r ∈ N, r ⊆ X ∧ Relative.Reads X D b r ∧
      ∃ z ∈ N, z = pair i r ∧ Ceiling.Point N χ z x

theorem unique_label (oc : OrdinalSet χ) (index : Injects A s J)
    (l : Label N χ X D J k x) (m : Label N χ X D J k y) : x = y := by
  obtain ⟨q,_,qk,i,_,b,_,rfl,r,_,u,a,_,_,rfl,p⟩ := l
  obtain ⟨q',_,qk',c,_,d,_,rfl,r',_,u',a',_,_,rfl,p'⟩ := m
  obtain ⟨rfl,rfl⟩ := pair_inj.mp (index.2 _ _ _ qk' qk)
  have eq := Relative.Reads.unique u u' a a'
  subst r'
  exact point_single oc p p'

def labelTest {α : Type (u+1)} {ctx : Env N α} {a b c d i x : α → ZFSet.{u}}
    (W : Space N) (hc : Slot ctx a) (hx : Slot ctx b) (hd : Slot ctx c)
    (hj : Slot ctx d) (hi : Slot ctx i) (hz : Slot ctx x) :
    Test ctx (fun v => Label N (a v) (b v) (c v) (d v) (i v) (x v)) :=
  ((Test.edge W Slot.new hi.up hj.up).and
    (splitTest W Slot.new (fun v j l => ∃ r ∈ N, r ⊆ b v.2 ∧ Relative.Reads (b v.2) (c v.2) l r ∧
      ∃ z ∈ N, z = pair j r ∧ Ceiling.Point N (a v.2) z (x v.2))
      ((subTest W Slot.new hx.up.up.up.up).and
        ((Test.reads W hx.up.up.up.up hd.up.up.up.up Slot.new.up Slot.new).and
          ((Test.pairIs W Slot.new.up.up.up Slot.new.up Slot.new).and
            (Ceiling.pointTest W hc.up.up.up.up.up Slot.new hz.up.up.up.up.up)).ex)).ex)).ex

theorem labelled (B : GroundZF M) (gen : Generic P G) (cm : χ ∈ M) (oc : OrdinalSet χ)
    (p : Pow M (prod (prod χ χ) P.carrier) A) (index : Injects (prod χ A) s J)
    (filter : ∀ x, x ∈ D ↔ ∃ q ∈ G, x = q.val)
    (h : x ∈ sectionH (extension P G) χ) :
    ∃ k ∈ s, Label (extension P G) χ (prod χ χ) D J k x := by
  have W := ground_space P B
  have V₀ := generic_space B gen
  have sub := ground_subset_extension P (B.basic.checkFragment P) gen
  have m := W.prod cm cm
  obtain ⟨Y,b⟩ := V₀.power (sub m)
  obtain ⟨z,zc,w⟩ := represent V₀ (sub cm) oc b h
  obtain ⟨i,ic,r,ry,rfl⟩ := mem_prod.mp (mem_sep.mp zc).1
  obtain ⟨rm,u⟩ := (b.2 _).mp ry
  obtain ⟨l,lm,d,c⟩ := reading P B gen m rm
  have la := (p.2 _).mpr ⟨lm,d⟩
  obtain ⟨k,q,_⟩ := index.1.2 _ (pair_mem_prod.mpr ⟨ic,la⟩)
  have a := sub (W.down cm ic)
  refine ⟨k,(pair_mem_prod.mp (index.1.1 q)).2,_,V₀.pairing a (sub lm),q,
    split_iff.mpr ⟨a,sub lm,r,rm,u,?_,_,V₀.pairing a rm,rfl,w⟩⟩
  intro y e
  refine (c _ e).trans ⟨fun ⟨v,t,n⟩ => ⟨_,(filter _).mpr ⟨v,t,rfl⟩,n⟩,?_⟩
  rintro ⟨v,t,n⟩
  obtain ⟨w,l,rfl⟩ := (filter _).mp t
  exact ⟨w,l,n⟩

end MixedBV.Ground.Relative.Native.Signed.Fusion.Uniformity
end
