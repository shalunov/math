import IU11122CheckedSymbols

set_option maxHeartbeats 14000000
set_option maxRecDepth 5000
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU11121.Forcing IU11121.Extension IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h o z μ ν : V.obj}
variable {A B C D E F K M L Q T X Y Z U H S W I J R₀ τ σ eMap : V.obj}

variable {m α β δ γ π ρ θ η ζ ξ κ π₀ : V.obj}

variable {N O Λ Δ Γ Ξ Φ Ψ Θ : V.obj}

variable {R : Forcing.Order V.toSets} (P : Presentation R) {G : Set V.obj}
    (gen : Generic R G)
local notation "𝓔" => extension P gen
local notation "ι" => check P gen

theorem checked_slot :
    Slot 𝓔 (ι π) (ι n) (ι a) (ι u) ↔ Slot V π n a u := by
  have eq : ι (V.ordered n a) = (𝓔).ordered (ι n) (ι a) := old_ordered P gen _ _
  constructor
  · rintro ⟨_,rfl,h⟩
    rw [← eq] at h
    exact ⟨_,rfl,(old_edge P gen _ _ _).mp h⟩
  rintro ⟨_,rfl,h⟩
  exact ⟨ι (V.ordered n a),eq,(old_edge P gen _ _ _).mpr h⟩

theorem checked_address (ad : Address V π ρ i n a t) :
    Address 𝓔 (ι π) (ι ρ) (ι i) (ι n) (ι a) (ι t) := by
  obtain ⟨u,h,k⟩ := ad
  exact ⟨ι u,(checked_slot P gen).mpr h,(checked_slot P gen).mpr k⟩

theorem old_address {t : (𝓔).obj}
    (ad : Address 𝓔 (ι π) (ι ρ) (ι i) (ι n) (ι a) t) :
    ∃ w, ι w = t ∧ Address V π ρ i n a w := by
  obtain ⟨u,h,k⟩ := ad
  obtain ⟨_,_,_,eu⟩ := edge_from_ground P gen h.choose_spec.2
  obtain ⟨_,_,_,et⟩ := edge_from_ground P gen k.choose_spec.2
  subst u t
  exact ⟨_,rfl,_,(checked_slot P gen).mp h,(checked_slot P gen).mp k⟩

theorem checked_pair (pa : Paired V π ρ e l w) :
    Paired 𝓔 (ι π) (ι ρ) (ι e) (ι l) (ι w) := by
  intro t
  rw [← check_tag_one P gen]
  constructor
  · intro m
    obtain ⟨i,mi,rfl⟩ := (old_members P gen w t).mp m
    rcases (pa _).mp mi with ⟨n,a,ad,h⟩|⟨n,q,x,ad,h,mq⟩
    · exact .inl ⟨ι n,ι a,checked_address P gen ad,(old_edge P gen _ _ _).mpr h⟩
    exact .inr ⟨ι n,ι q,ι x,checked_address P gen ad,(old_edge P gen _ _ _).mpr h,
      (old_iff P gen _ _).mpr mq⟩
  rintro (⟨n,a,ad,h⟩|⟨n,q,x,ad,h,mq⟩)
  · obtain ⟨n,a,rfl,rfl⟩ := edge_from_ground P gen h
    obtain ⟨i,rfl,s⟩ := old_address P gen (i := V.empty) ad
    exact (old_iff P gen _ _).mpr ((pa i).mpr (.inl ⟨_,_,s,(old_edge P gen _ _ _).mp h⟩))
  obtain ⟨n,x,rfl,rfl⟩ := edge_from_ground P gen h
  obtain ⟨q,mq0,rfl⟩ := (old_members P gen x q).mp mq
  obtain ⟨i,rfl,s⟩ := old_address P gen ad
  exact (old_iff P gen _ _).mpr ((pa i).mpr (.inr ⟨_,_,_,s,(old_edge P gen _ _ _).mp h,mq0⟩))

theorem checked_input {S' : (𝓔).obj} (hs : ∀ x, V.mem x S ↔ SignedCut V x)
    (ht : ∀ x, (𝓔).mem x S' ↔ SignedCut 𝓔 x) (inp : ChartInput V S π ρ w e l) :
    ChartInput 𝓔 S' (ι π) (ι ρ) (ι w) (ι e) (ι l) :=
  ⟨check_map P gen inp.1,signed_map_check P gen hs ht inp.2.1,checked_pair P gen inp.2.2⟩

end
end IU11122
