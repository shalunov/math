import IU4102GuardedOriginal
import IU4102HiddenKeyTable

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU311Internal IU4101RawPayload
open IU4101BottomBoard IU4101ZeroPrefix Classical
noncomputable section
namespace IU4102.Native
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
attribute [local instance] instRosterMem
set_option maxHeartbeats 9000000
set_option maxRecDepth 9000
variable {X Y B T x y f g p q z₀ d v j k i a w I z o e N₀ h c₀ c₁ p₀ p₁ e₀ e₁ q₀ q₁ V₀ V₁ : M.obj}

open IU4101Fusion IU4101LookupPoolAlignment IU4101Chart
variable {θ F₀ : M.obj}

open IU4101CanonicalRawPoint IU4102PreparedSplit

theorem guardedHidden (s : Setting M) (ad : IU4102.AD M.omega)
    (ht : IU4102.ord θ) (ls : IU4101.MapList s.P.X s.J s.P.a θ F₀) :
    ∃ b : Batch M, ∃ t I z o e N h u v T S J U D D₀ d m,
      Actual s b D₀ ∧ HiddenLookup b.table ∧
      GlobalAgreement M.omega s.P.a s.L s.W s.P.X s.P.O s.J s.B s.E θ F₀
        t I z o e N h u v T S J U D s.R D₀ (route s b) d m ∧
      GuardedTypes s I z o N F₀ t J (IU4101LookupPoolAlignment.Aligned b.p) := by
  obtain ⟨b,t,I,z,o,e,N,h,u,v,T,S,J,U,D,D₀,_,_,a,g,guards⟩ := guardedOriginal s ad ht ls
  obtain ⟨table,lookup,key⟩ := hidden_table M
  obtain ⟨F,gf,f⟩ := actual_canonical_point (T:=s.T) (B:=s.B) (C:=s.C) (E:=s.E)
    a.raw table s.trees s.zero s.allocation
  let b' : Batch M := { b with table := table, F := F }
  have actual : Actual s b' D₀ := ⟨a.bank,a.raw,a.located,a.sections,lookup,gf,f⟩
  obtain ⟨_,_,_,_,_,_,_,diag⟩ := s.diagram
  obtain ⟨gr,br',cuts⟩ := all_cuts s b' actual
  have br := original_borel s (fun _ _ v => (IU4103.typed gr v).1) br'
  have eq := diag.equivalence (u := s.P.a) (D := s.P.X) (fun _ h' => h') (fun _ h' => h')
  obtain ⟨d,m,rc,desc,images⟩ := g.physical.agreement.intoRange s.P.H eq
    g.physical.classes g.physical.read g.domain gr br cuts g.physical.disagreement.ranks
  exact ⟨b',t,I,z,o,e,N,h,u,v,T,S,J,U,D,D₀,d,m,actual,key,
    ⟨g.physical,g.shared,g.core,g.domain,gr,br',cuts,rc,desc,images⟩,guards⟩

#print axioms guardedHidden
end IU4102.Native
