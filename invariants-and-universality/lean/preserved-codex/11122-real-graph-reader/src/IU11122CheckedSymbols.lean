import IU11122SymbolChart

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

theorem signedQ_check (hq : SignedQ V q) : SignedQ 𝓔 (ι q) := by
  obtain ⟨_,hq'⟩ := hq.rise
  exact (rise_check P gen hq').valid.1

theorem signedLT_check (hq : SignedQ V q) (hr : SignedQ V r) :
    SignedLT 𝓔 (ι q) (ι r) ↔ SignedLT V q r := by
  obtain ⟨_,u⟩ := hq.rise
  obtain ⟨_,v⟩ := hr.rise
  exact (rise_order (rise_check P gen u) (rise_check P gen v)).trans
    ((check_comparison P gen u.valid.2.1 v.valid.2.1).trans (rise_order u v).symm)

theorem signedCut_check (hx : SignedCut V x) : SignedCut 𝓔 (ι x) := by
  obtain ⟨⟨a,ma⟩,⟨b,hb,nb⟩,round,down⟩ := hx
  refine ⟨⟨ι a,(old_iff P gen _ _).mpr ma⟩,
    ⟨ι b,signedQ_check P gen hb,fun h => nb ((old_iff P gen _ _).mp h)⟩,?_,?_⟩
  · intro u mu
    obtain ⟨s,ms,rfl⟩ := (old_members P gen x _).mp mu
    obtain ⟨hs,t,mt,lt⟩ := round s ms
    exact ⟨signedQ_check P gen hs,ι t,(old_iff P gen _ _).mpr mt,
      (signedLT_check P gen hs (round t mt).1).mpr lt⟩
  intro u v hu mv lt
  obtain ⟨s,hs,rfl⟩ := signed_old P gen hu
  obtain ⟨t,mt,rfl⟩ := (old_members P gen x _).mp mv
  exact (old_iff P gen _ _).mpr (down _ _ hs mt ((signedLT_check P gen hs (round _ mt).1).mp lt))

theorem checked_inj (mf : V.Map f X Y) (inj : V.InjOn f X) :
    (𝓔).InjOn (ι f) (ι X) := by
  intro u v mu mv eq
  obtain ⟨a,ma,rfl⟩ := (old_members P gen X _).mp mu
  obtain ⟨b,mb,rfl⟩ := (old_members P gen X _).mp mv
  rw [check_app P gen mf ma,check_app P gen mf mb] at eq
  exact congrArg ι (inj _ _ ma mb (check_injective P gen eq))

theorem checked_slots (sl : Slots V J Q B π ρ) :
    Slots 𝓔 (ι J) (ι Q) (ι B) (ι π) (ι ρ) := by
  obtain ⟨jp,hq,cp,mp,ip,mr,ir⟩ := sl
  refine ⟨check_product P gen jp,?_,check_product P gen cp,check_map P gen mp,
    checked_inj P gen mp ip,check_map P gen mr,checked_inj P gen mr ir⟩
  intro u
  apply (show (𝓔).mem u (ι Q) ↔ ∃ q, V.mem q Q ∧ ι q = u from old_members P gen Q u).trans
  constructor
  · rintro ⟨q,m,rfl⟩
    exact signedQ_check P gen ((hq _).mp m)
  intro h
  obtain ⟨q,m,e⟩ := signed_old P gen h
  exact ⟨_,(hq _).mpr m,e⟩

theorem signed_map_check {S' : (𝓔).obj} (hs : ∀ x, V.mem x S ↔ SignedCut V x)
    (ht : ∀ x, (𝓔).mem x S' ↔ SignedCut 𝓔 x) (mf : V.Map f X S) :
    (𝓔).Map (ι f) (ι X) S' := by
  have m := check_map P gen mf
  refine ⟨m.1,fun i mi => ⟨?_,(m.2 _ mi).2⟩⟩
  obtain ⟨x,mx,e⟩ := (old_members P gen S _).mp (m.2 _ mi).1
  exact (ht _).mpr (e ▸ signedCut_check P gen ((hs _).mp mx))

end
end IU11122
