import IU1772PlacementSeed
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 6000000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Placement
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {d l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}
variable {P : InternalForcing M} {G : Set P.Conditions}

variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

def config (M t A O H j K C : ZFSet.{u}) :=
  seed A j K C (pairSep (StepLe M O) C C) (guest M t C K) (pull M (prod t t) C H)

theorem config_mem (W : Space M) (tm : t ∈ M) (am : A ∈ M) (om : O ∈ M) (hm : H ∈ M)
    (jm : j ∈ M) (km : K ∈ M) (cm : C ∈ M) :
    config M t A O H j K C ∈ M :=
  insert_mem W jm (insert_mem W km (insert_mem W cm (insert_mem W (Prefix.order_mem W cm om)
    (insert_mem W (guest_mem W tm cm km) (insert_mem W (pull_mem W (W.prod tm tm) cm hm) am)))))

theorem envelope (W : Space M) (tm : t ∈ M) (em : e ∈ M) (am : A ∈ M) (om : O ∈ M)
    (hm : H ∈ M) (dm : D ∈ M) (pv : Pow M D V) :
    ∃ X ∈ M, ∀ j ∈ e, ∀ K ∈ books M D t, ∀ C ∈ V, config M t A O H j K C ∈ X := by
  obtain ⟨P,p⟩ := W.power (W.prod dm dm)
  obtain ⟨Q,q⟩ := W.power (W.prod (W.prod tm tm) dm)
  obtain ⟨X,x⟩ := W.power (W.union em (W.union (books_mem W dm tm)
    (W.union pv.1 (W.union p.1 (W.union q.1 am)))))
  refine ⟨_,x.1,?_⟩
  intro j je K k C c
  have km := (books_iff.mp k).2.1
  obtain ⟨cm,s⟩ := (pv.2 _).mp c
  have z : pairSep (StepLe M O) C C ∈ P := by
    refine (p.2 _).mpr ⟨Prefix.order_mem W cm om,?_⟩
    intro a m
    obtain ⟨x,u,y,v,rfl⟩ := mem_prod.mp (rel_sub m)
    exact pair_mem_prod.mpr ⟨s u,s v⟩
  have bound {Y} (ym : Y ∈ M) (sub : Y ⊆ prod (prod t t) C) : Y ∈ Q := by
    refine (q.2 _).mpr ⟨ym,?_⟩
    intro a m
    obtain ⟨x,u,y,v,rfl⟩ := mem_prod.mp (sub m)
    exact pair_mem_prod.mpr ⟨u,s v⟩
  have w := bound (guest_mem W tm cm km) rel_sub
  have b := bound (pull_mem W (W.prod tm tm) cm hm) rel_sub
  refine (x.2 _).mpr ⟨config_mem W tm am om hm (W.down em je) km cm,seed_sub.mpr ?_⟩
  simp only [mem_union]
  refine ⟨.inl je,.inr (.inl k),.inr (.inr (.inl c)),.inr (.inr (.inr (.inl z))),
    .inr (.inr (.inr (.inr (.inl w)))),.inr (.inr (.inr (.inr (.inl b)))),?_⟩
  intro x m
  simp only [mem_union]
  exact .inr (.inr (.inr (.inr (.inr m))))

end MixedBV.Ground.Relative.Native.Signed.Fusion.Placement
end
