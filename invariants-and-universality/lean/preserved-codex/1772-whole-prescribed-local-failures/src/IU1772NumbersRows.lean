import IU1772NumbersUpper
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 900000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Numbers
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}
theorem long_row (W : Space N) (h : Arithmetic N n t) (am : A ∈ N)
    (sub : A ⊆ t) (u : High t A) : Below N n A := by
  obtain ⟨D,dn,_⟩ := h.room
  have ia := Indexed.sub W (high_index W h.tm h.rt h.nt dn) am sub
  have d : Defined N n A Unused := by
    intro X xm
    exact relation W (W.prod h.idx.1 xm) am (two am xm) _
      (splitTest W Slot.new.up
        (fun (w : ZFSet.{u} × ZFSet.{u} × ZFSet.{u}) i f => Unused i f w.1)
        (Test.every W Slot.new.up
          (Test.edge W Slot.new Slot.new.up.up.up Slot.new.up).not))
  have step : ∀ i ∈ n, ∀ f ∈ N, Governed i A f Unused → ∃ z ∈ A, Unused i f z := by
    intro i k f fm b
    have fn : IsFunc i t f := by
      refine ⟨?_,b.1.2⟩
      intro z s
      obtain ⟨x,l,y,j,rfl⟩ := mem_prod.mp (b.1.1 s)
      exact pair_mem_prod.mpr ⟨l,sub j⟩
    obtain ⟨w,wt,p⟩ := bounded_func h.rt (h.rt.1.1.1 _ h.nt _ k) fm fn
    obtain ⟨z,j,wz⟩ := u w wt
    exact ⟨z,j,fun _ l v => mem_asymm wz (p _ l _ v)⟩
  obtain ⟨f,m,b⟩ := recursive W h.idx.1 h.reg.1.1 ia d step
  refine ⟨f,m,b.1,?_⟩
  intro i j z p q
  obtain ⟨l,k⟩ := pair_mem_prod.mp (b.1.1 p)
  have r := (pair_mem_prod.mp (b.1.1 q)).1
  rcases h.reg.1.1.2.2 _ l _ r with a|a|a
  · exact (b.2 _ r _ q _ a (part_pair.mpr ⟨p,a,k⟩)).elim
  · exact a
  exact (b.2 _ l _ p _ a (part_pair.mpr ⟨q,a,k⟩)).elim

variable (d₀ : Data M D L V T E J X Y) (hi : i ∈ D) (lbl : Labels L V T E i n t e)
local notation "P₀" => Bank.site (Data.bank d₀) hi
variable (B : GroundZF M)
variable (hn : n ∈ M) (ht : t ∈ M) {Y' : ZFSet.{u}} (hy : Pow M (prod t t) Y')
local notation "Q₀" => firstOrder (Data.space d₀) hn ht hy
local notation "A₀" => together (Data.space d₀) P₀ Q₀

local notation "A₁" => fixed (e := e) d₀ hi hn ht hy ∅
local notation "H₀" => host M t (InternalForcing.carrier A₀)
local notation "Ψ" => enlarged M t (InternalForcing.orderCode A₀) H₀
local notation "D₁" => raw M (InternalForcing.carrier A₀) n t e
include lbl B in
theorem prepared_long (h : Hyp M D L) {G : Set (P₀).Conditions} (g : Generic P₀ G) :
    let Np := extension P₀ G
    ∃ R ∈ Np, R ⊆ prod e t ∧ LockedIntersections M n t e R ∧
      ∀ j ∈ e, Below Np n (payload t R j) := by
  obtain ⟨U,_,read⟩ := prepared_rows d₀ hi lbl B h
  obtain ⟨_,_,rt,_,l,w,_,hit⟩ := read G g
  have W := generic_space B g
  have a := arithmetic d₀ hi lbl g B h rt
  have sub := ground_subset_extension P₀ (B.basic.checkFragment P₀) g
  have em := sub (d₀.space.down d₀.bound lbl.2.2.1)
  have dn := (d₀.true_labels hi lbl).1
  have high : High t t := fun _ k => larger W a.idx.1 a.nt dn a.tm rt k
  have um := U.mem G
  refine ⟨_,um,l.1,w,?_⟩
  intro j k
  refine long_row W a (payload_mem' W a.tm um (W.down em k)) (fun _ y => (payload_iff.mp y).1) ?_
  intro x xt
  obtain ⟨C,cm,c,z⟩ := tail_club W a.tm rt.1.1 high xt
  obtain ⟨y,v,_,_,p⟩ := hit _ k _ cm c
  exact ⟨_,payload_iff.mpr ⟨c.1 v,p⟩,z _ v⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Numbers
end
