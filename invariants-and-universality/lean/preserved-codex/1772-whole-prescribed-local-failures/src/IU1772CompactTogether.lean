import IU1772CompactList
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Compact
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}
variable (W : Space N) (Q : InternalForcing N) (zm : Z ∈ N)
local notation "C₁" => InternalForcing.carrier Q
local notation "O₁" => InternalForcing.orderCode Q
local notation "L₀" => lowOrder W Q zm
include W zm in
theorem simultaneous {P : InternalForcing M} (shape : Shaped C₁) (cl : ExactClosed Q n)
    (idx : Indexed N C₁) (sg : ∀ a ∈ C₁, a ∈ P.carrier)
    (le : ∀ a ∈ C₁, ∀ b ∈ C₁, pair a b ∈ O₁ → pair a b ∈ P.orderCode)
    (cm : P.carrier ∈ N) (am : P.orderCode ∈ N) (rm : R ∈ N) (tm : t ∈ N)
    (jm : j ∈ N) (xm : x ∈ N) (fm : f ∈ N) (sm : SmallIn N n f)
    (hn : n ∈ N) (o : OrdinalSet n)
    (dec : ∀ y ∈ Z, ∀ p : Q.Conditions, Under p.val Z →
      ∃ q, Q.le q p ∧ Under q.val Z ∧ Verdict P.carrier P.orderCode R x y q.val)
    (p : Q.Conditions) (pu : Under p.val Z) :
    ∃ q, Q.le q p ∧ Under q.val Z ∧ ∀ y ∈ Z, ∀ w ∈ t, pair j (image y w) ∈ f →
      Verdict P.carrier P.orderCode R x y q.val := by
  obtain ⟨I,l,_,b,bm,k⟩ := sm
  have mc := targets_code W cm am rm zm tm jm xm fm bm (W.down hn l) (L₀).carrier_mem
  have dd (y) (u : y ∈ Z) (r : (L₀).Conditions) :
      ∃ q, (L₀).le q r ∧ Verdict P.carrier P.orderCode R x y q.val := by
    obtain ⟨v,vr,w,h⟩ := dec y u (Compact.old W Q zm r) ((low_mem W Q zm _).mp r.property).2
    let q : (L₀).Conditions := ⟨_,(low_mem W Q zm _).mpr ⟨v.property,w⟩⟩
    exact ⟨q,(low_le W Q zm q r).mpr vr,h⟩
  have i := Indexed.sub W idx (L₀).carrier_mem (fun _ u => ((low_mem W Q zm _).mp u).1)
  let p' : (L₀).Conditions := ⟨_,(low_mem W Q zm _).mpr ⟨p.property,pu⟩⟩
  obtain ⟨_,_,_,q,qp,all⟩ := meet_list W hn o i (low_closed W Q zm shape cl) l mc
    (targets_dense L₀ k dd) p'
  obtain ⟨qc,qu⟩ := (low_mem W Q zm _).mp q.property
  refine ⟨⟨_,qc⟩,(low_le W Q zm q p').mp qp,qu,?_⟩
  intro y yz w wt h
  obtain ⟨i,r,_⟩ := k.1.2 _ h
  obtain ⟨a,_,d,v⟩ := all i (pair_mem_prod.mp (k.1.1 r)).2
  have ac := ((low_mem W Q zm _).mp a.property).1
  exact decided_mono (P := P) (s := ⟨_,sg _ qc⟩) (r := ⟨_,sg _ ac⟩)
    (le _ qc _ ac ((low_le W Q zm q a).mp v)) ((rel_pair.mp d).2.2 y yz w wt h r)
end MixedBV.Ground.Relative.Native.Signed.Fusion.Compact
end
