import B2RankBlocks
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}
open IU16410.ZFCModel.Bank13B2 StemCode Rise
variable {π A U D H L R Q K Z P F N W : V.obj}

variable {i j n d e y₀ y₁ D₀ D₁ J δ : V.obj} {r : Bool}
variable {I E G σ μ ℬ ℛ χ Z₀ Δ : V.obj}
open IU13B1.Large
variable {κ ξ₀ ν₀ Y₀ Z₁ D₂ R₀ J₀ P₀ e₀ : V.obj}

variable (a : Inaccessible V κ) (v : levels V κ H)
local notation "W₀" => rankModel a v

/-- Every parameter of the actual rank, including non-reals. The
    external block is in V. There is no class of indiscernibles
    hypothesized in the smaller model. -/
def rankParameters :=
  ∀ x : (W₀).obj, ∃ α Y R β f B T g,
    Marked W₀ α Y R β f B T g x ∧ sharpLiteralConstructible W₀ B x ∧
    sharpLiteralConstructible W₀ B g ∧ sharpLiteralConstructible W₀ B T ∧
    ∃ X J p, boundedMarkBlock V κ B.val β.val X J p ∧
      V.sub X (V.app H κ) ∧
      (∀ y : (W₀).obj, sharpLiteralConstructible W₀ ((W₀).adjoin B β) y ↔ V.mem y.val X) ∧
      (∀ s : Nat → (W₀).obj, ∀ φ, sharpSat W₀ ((W₀).adjoin B β) s φ ↔
        sharpClassSat V.mem (fun z => V.mem z X) (fun i => (s i).val) φ) ∧
      ∀ (ν D : (W₀).obj), (W₀).Ordinal ν → (W₀).sub D ν → (W₀).AtMost D (W₀).omega →
        ∃ q, V.Map q D.val J ∧ V.InjOn q D.val ∧
          ∀ i j, V.mem i D.val → V.mem j D.val → (V.mem (V.app q i) (V.app q j) ↔ V.mem i j)

theorem omegaOneGood.parameters (l : omegaOneGood V κ) : rankParameters a v := by
  intro x
  obtain ⟨α,Y,R,β,f,B,T,g,h⟩ := encode_root W₀ x
  obtain ⟨m,n,p⟩ := sharp_marked_actual_packet_in h
  obtain ⟨X,J,q,b,s,t,u,r⟩ := rank_mark_block a v l B β h.addresses.ord h.bounded
  refine ⟨α,Y,R,β,f,B,T,g,h,m,n,p,X,J,q,b,s,t,u,?_⟩
  rintro ν D o d ⟨k,j,e⟩
  have cap : V.AtMost D.val V.omega := by
    refine ⟨k.val,(RankSets.map_iff a v k D (W₀).omega).mp j,?_⟩
    intro i l iD lD eq
    let i' : (W₀).obj := ⟨i,sharp_actual_rank_member a v D iD⟩
    let l' : (W₀).obj := ⟨l,sharp_actual_rank_member a v D lD⟩
    have u := (RankSets.map_iff a v k D (W₀).omega).mp j
    have h₁ : V.app k.val i = ((W₀).app k i').val := map_at u (j.2 i' iD).2
    have h₂ : V.app k.val l = ((W₀).app k l').val := map_at u (j.2 l' lD).2
    exact congrArg Subtype.val (e i' l' iD lD (Subtype.ext (h₁.symm.trans (eq.trans h₂))))
  exact r _ _ ((RankSets.ordinal_iff a v ν).mp o) ((RankSets.sub_iff a v D ν).mp d) cap


end IU13B2.Dyadic.InternalTree.Loom
