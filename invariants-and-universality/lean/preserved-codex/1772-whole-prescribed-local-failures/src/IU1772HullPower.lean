import IU1772SpineProduct
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Hulls
open IUActualGroundForcing ZFSet Thin Spines
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {d h l s Z I B₀ : ZFSet.{u}}
variable {P : InternalForcing M}


def HasIndex (M N U : ZFSet.{u}) := U ∈ N ∧ ∃ X, Indexed M X ∧ Below N U X

def AllIndexed (M N : ZFSet.{u}) := ∀ {U : ZFSet.{u}}, Indexed M U → Indexed N U

theorem in_extension (W : Space N) (tr : AllIndexed M N) (h : HasIndex M N U) :
    Indexed N U := by
  obtain ⟨um,X,i,b⟩ := h
  obtain ⟨xm,s,sm,r,k⟩ := tr i
  exact ⟨um,s,sm,r,compose_injections W um xm sm b k⟩

theorem filter_set (B : GroundZF M) {G : Set P.Conditions} (gen : Generic P G) :
    ∃ D ∈ extension P G, ∀ x, x ∈ D ↔ ∃ p ∈ G, x = p.val := by
  have W := ground_space P B
  have m := P.carrier_mem
  have r : pairSep (fun a b => a = b) P.carrier P.carrier ∈ M :=
    relation W m m (two m m) _ (Test.eq Slot.new.up Slot.new)
  obtain ⟨Z,h⟩ := reify P B m r rel_sub
  refine ⟨_,Z.mem G,fun x => (h gen x).trans ?_⟩
  exact ⟨fun ⟨p,k,l⟩ => ⟨p,k,(rel_pair.mp l).2.2⟩,
    fun ⟨p,k,l⟩ => ⟨p,k,rel_pair.mpr ⟨l.symm ▸ p.property,p.property,l⟩⟩⟩

theorem ground_index_power (B : GroundZF M) (H : Hyp M D L) (hp : Indexed M P.carrier)
    {G : Set P.Conditions} (gen : Generic P G)
    (tr : AllIndexed M (extension P G)) (hx : Indexed M X)
    (hy : Pow (extension P G) X Y) : HasIndex M (extension P G) Y := by
  have W := ground_space P B
  have V := generic_space B gen
  have sub := ground_subset_extension P (B.basic.checkFragment P) gen
  have ix := Indexed.product W H hx hp
  obtain ⟨U,hu⟩ := W.power ix.1
  have iu := Indexed.power W H ix hu
  obtain ⟨C,cm,c⟩ := filter_set B gen
  let R := pairSep (fun a F => ∀ x ∈ X, x ∈ a ↔ ∃ p ∈ C, pair x p ∈ F) Y U
  have v := two (sub hx.1) cm
  have rm : R ∈ extension P G := relation V hy.1 (sub hu.1) v _
    (Test.every V (parameter v 0).up.up ((Test.mem Slot.new Slot.new.up.up).iff
      (Test.someIn V (parameter v 1).up.up.up
        (Test.edge V Slot.new.up Slot.new Slot.new.up.up))))
  refine ⟨hy.1,U,iu,thin_relation V hy.1 (tr iu) rm ?_ ?_⟩
  · intro a ay
    obtain ⟨F,m,r,h⟩ := reading P B gen hx.1 ((hy.2 _).mp ay).1
    have fu := (hu.2 _).mpr ⟨m,r⟩
    refine ⟨F,fu,rel_pair.mpr ⟨ay,fu,?_⟩⟩
    intro x k
    refine (h _ k).trans ⟨fun ⟨p,l,u⟩ => ⟨_,(c _).mpr ⟨p,l,rfl⟩,u⟩,?_⟩
    rintro ⟨p,l,u⟩
    obtain ⟨q,gq,rfl⟩ := (c _).mp l
    exact ⟨q,gq,u⟩
  intro a b F r s
  obtain ⟨ay,_,l⟩ := rel_pair.mp r
  obtain ⟨by',_,p⟩ := rel_pair.mp s
  have u := ((hy.2 _).mp ay).2
  have w := ((hy.2 _).mp by').2
  exact ZFSet.ext fun x => ⟨fun h => (p _ (u h)).mpr ((l _ (u h)).mp h),
    fun h => (l _ (w h)).mpr ((p _ (w h)).mp h)⟩

theorem index_power (B : GroundZF M) (H : Hyp M D L) (hp : Indexed M P.carrier)
    {G : Set P.Conditions} (gen : Generic P G)
    (tr : AllIndexed M (extension P G)) (u : HasIndex M (extension P G) U)
    (v : Pow (extension P G) U A) : HasIndex M (extension P G) A := by
  have W := generic_space B gen
  obtain ⟨m,X,hx,b⟩ := u
  obtain ⟨Y,hy⟩ := W.power (tr hx).1
  obtain ⟨_,Z,hz,r⟩ := ground_index_power B H hp gen tr hx hy
  exact ⟨v.1,Z,hz,compose_injections W v.1 hy.1 (tr hz).1
    (power_inj W m (tr hx).1 v hy b) r⟩

end MixedBV.Ground.Relative.Native.Signed.Fusion.Hulls
end
