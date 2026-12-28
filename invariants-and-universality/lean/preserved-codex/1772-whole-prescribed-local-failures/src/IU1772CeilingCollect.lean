import IU1772CeilingSelect
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Ceiling
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {d h l s Z I B₀ : ZFSet.{u}}
variable {P : InternalForcing M}
variable {S Z₀ Q Γ Ξ Ω Δ χ κ τ μ : ZFSet.{u}}


def Row (N s C F y k : ZFSet.{u}) :=
  split N k fun x j => ∃ z ∈ C, pair x z ∈ F ∧ View N s z x y j

theorem row_mem (W : Space N) (sm : s ∈ N) (cm : C ∈ N)
    (fm : F ∈ N) (vm : V ∈ N) (am : a ∈ N) :
    pairSep (Row N s C F) V (prod a s) ∈ N := by
  have v := (two sm cm).cons fm
  exact relation W vm (W.prod am sm) v _
    (splitTest W Slot.new
      (fun (w : ZFSet.{u} × ZFSet.{u} × ZFSet.{u}) x j => ∃ z ∈ C, pair x z ∈ F ∧ View N s z x w.2.1 j)
      (Test.someIn W (parameter v 2).up.up.up.up
        ((Test.edge W Slot.new.up.up Slot.new (parameter v 0).up.up.up.up.up).and
          (viewTest W (parameter v 1).up.up.up.up.up Slot.new Slot.new.up.up
            Slot.new.up.up.up.up Slot.new.up))))

theorem row_unique (o : OrdinalSet s) (one : Single F)
    (p : Row N s C F y k) (q : Row N s C F w k) : y = w := by
  obtain ⟨x,_,j,_,rfl,z,_,b,h⟩ := p
  obtain ⟨_,_,r,_,d,t⟩ := split_iff.mp q
  exact view_unique o h (one x r z d b ▸ t)

theorem row_cover (W : Space N) (sm : s ∈ N) (os : OrdinalSet s) (cm : C ∈ N)
    (fm : F ∈ N) (vm : V ∈ N) (tr : Transitive V) (am : a ∈ N)
    (av : a ⊆ V) (one : Single F)
    (h : ∀ x ∈ a, ∃ z ∈ C, pair x z ∈ F ∧ ∃ i ∈ s, View N s z x x i)
    (idx : Indexed N (prod a s)) :
    ∃ U ∈ N, Transitive U ∧ a ⊆ U ∧ Below N U (prod a s) := by
  let R := pairSep (Row N s C F) V (prod a s)
  have rm : R ∈ N := row_mem W sm cm fm vm am
  let U := ZFSet.sep (fun y => ∃ k ∈ prod a s, pair y k ∈ R) V
  have v := two idx.1 rm
  have um : U ∈ N := sep_mem W vm v _
    (Test.someIn W (parameter v 0) (Test.edge W input.up Slot.new (parameter v 1).up))
  have put {x y z j} (yv : y ∈ V) (xa : x ∈ a) (js : j ∈ s) (zc : z ∈ C)
      (xz : pair x z ∈ F) (p : View N s z x y j) : y ∈ U := by
    have k := pair_mem_prod.mpr ⟨xa,js⟩
    exact mem_sep.mpr ⟨yv,_,k,rel_pair.mpr ⟨yv,k,
      split_iff.mpr ⟨W.down am xa,W.down sm js,z,zc,xz,p⟩⟩⟩
  refine ⟨U,um,?_,?_,thin_relation W um idx rm (fun _ k => (mem_sep.mp k).2) ?_⟩
  · intro y l w m
    obtain ⟨yv,k,u,b⟩ := mem_sep.mp l
    obtain ⟨x,xa,j,_,rfl⟩ := mem_prod.mp u
    obtain ⟨_,_,z,zc,xz,p⟩ := split_iff.mp (rel_pair.mp b).2.2
    obtain ⟨i,is',q⟩ := view_down p m
    exact put (tr _ yv m) xa is' zc xz q
  · intro x k
    obtain ⟨z,zc,xz,i,is',p⟩ := h _ k
    exact put (av k) k is' zc xz p
  exact fun _ _ _ p q => row_unique os one (rel_pair.mp p).2.2 (rel_pair.mp q).2.2

end MixedBV.Ground.Relative.Native.Signed.Fusion.Ceiling
end
